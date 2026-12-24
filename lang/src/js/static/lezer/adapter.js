module.exports = function makeAdapter(lrMod, loadParser, terms, namemap) {
  function FastPos(sr, sc, sch, er, ec, ech) {
    this.startRow = sr;
    this.startCol = sc;
    this.startChar = sch;
    this.endRow = er;
    this.endCol = ec;
    this.endChar = ech;
  }
  FastPos.prototype.toString = function(showSpan) {
    return showSpan
      ? (this.startRow + ":" + this.startCol + "-" + this.endRow + ":" + this.endCol)
      : (this.startRow + ":" + this.startCol);
  };
  FastPos.prototype.posAtStart = function() {
    return new FastPos(this.startRow, this.startCol, this.startChar, this.startRow, this.startCol, this.startChar);
  };
  FastPos.prototype.posAtEnd = function() {
    return new FastPos(this.endRow, this.endCol, this.endChar, this.endRow, this.endCol, this.endChar);
  };
  FastPos.prototype.combine = function(that) {
    var a = this.startChar < that.startChar ? this : that;
    var b = this.endChar < that.endChar ? that : this;
    return new FastPos(a.startRow, a.startCol, a.startChar, b.endRow, b.endCol, b.endChar);
  };

  var curPosToSlot = new Int32Array(0);
  var curSlotTerm = new Int32Array(0);
  var curSlotEnd = new Int32Array(0);
  var curLen = 0;

  var pyretTokens = new lrMod.ExternalTokenizer(function(inp) {
    var p = inp.pos;
    if (p >= curLen) return;
    var sl = curPosToSlot[p];
    if (sl < 0) return;
    var tm = curSlotTerm[sl];
    if (tm >= 0) inp.acceptTokenTo(tm, curSlotEnd[sl]);
  });

  var parser = loadParser(function(id) {
    if (id === "@lezer/lr") return lrMod;
    if (id === "./tokens") return { pyretTokens: pyretTokens };
    throw new Error("Unexpected Lezer dependency: " + id);
  }).parser;

  function buildInst() {
    var tokNameToTerm = Object.create(null);
    var tKeys = Object.keys(terms);
    for (var k = 0; k < tKeys.length; k++) {
      var key = tKeys[k];
      var val = terms[key];
      tokNameToTerm[key] = val;
      tokNameToTerm[key.replace(/_/g, "-")] = val;
    }
    var types = parser.nodeSet.types;
    var typeLen = types.length;
    var idIsSpace = new Uint8Array(typeLen);
    var idIsErr = new Uint8Array(typeLen);
    var idIsNonterm = new Uint8Array(typeLen);
    var idWrapName = new Array(typeLen).fill(null);
    var idMappedName = new Array(typeLen);
    for (var i = 0; i < typeLen; i++) {
      var nt = types[i];
      var nm = nt.name;
      if (nt.isError) idIsErr[i] = 1;
      if (nm === "Space") idIsSpace[i] = 1;
      if (nm === "Program") {
        idIsNonterm[i] = 1;
        idMappedName[i] = "program";
      } else if (Object.prototype.hasOwnProperty.call(namemap, nm)) {
        idIsNonterm[i] = 1;
        var mapped = namemap[nm];
        idMappedName[i] = mapped;
        if (mapped === "trailing-opt-comma-binops") idWrapName[i] = "comma-binops";
        else if (mapped === "trailing-opt-comma-ann-field") idWrapName[i] = "comma-ann-field";
      } else {
        idMappedName[i] = nm.replace(/_/g, "-");
      }
    }
    return {
      spaceTerm: terms.Space,
      tokNameToTerm: tokNameToTerm,
      idIsSpace: idIsSpace,
      idIsErr: idIsErr,
      idIsNonterm: idIsNonterm,
      idWrapName: idWrapName,
      idMappedName: idMappedName
    };
  }

  var inst = null;

  var scratchPosToSlot = new Int32Array(262144).fill(-1);
  var scratchSlotTerm = new Int32Array(131072);
  var scratchSlotEnd = new Int32Array(131072);

  function parseToRnglr(toks, src) {
    if (inst === null) inst = buildInst();
    var len = src.length;
    if (len + 1 > scratchPosToSlot.length) {
      scratchPosToSlot = new Int32Array(len + 65536).fill(-1);
    }
    toks.tokenizeFrom(src);
    var slotTok = [];
    var slotPos = [];
    var touchedPositions = [];
    var slotCount = 0;

    function pushSlot(startPos, endPos, term, tok, pos) {
      if (slotCount >= scratchSlotTerm.length) {
        var nTerm = new Int32Array(scratchSlotTerm.length * 2);
        nTerm.set(scratchSlotTerm);
        scratchSlotTerm = nTerm;
        var nEnd = new Int32Array(scratchSlotEnd.length * 2);
        nEnd.set(scratchSlotEnd);
        scratchSlotEnd = nEnd;
      }
      var idx = slotCount++;
      scratchPosToSlot[startPos] = idx;
      touchedPositions.push(startPos);
      scratchSlotTerm[idx] = term;
      scratchSlotEnd[idx] = endPos;
      slotTok.push(tok);
      slotPos.push(pos);
    }

    var prev = 0;
    var firstTokPos = null;
    var eofPos = null;
    var spaceTerm = inst.spaceTerm;
    var lut = inst.tokNameToTerm;
    while (toks.hasNext()) {
      var tk = toks.next();
      var p = tk.pos;
      if (tk.name === "EOF") {
        eofPos = new FastPos(p.startRow, p.startCol, p.startChar, p.endRow, p.endCol, p.endChar);
        break;
      }
      var tid = lut[tk.name];
      if (tid === undefined) {
        for (var ti = 0; ti < touchedPositions.length; ti++) {
          scratchPosToSlot[touchedPositions[ti]] = -1;
        }
        var lexErr = new Error("LEZER_PARSE_ERROR");
        lexErr.lezerParseError = { from: p.startChar, to: p.endChar };
        throw lexErr;
      }
      var fpos = new FastPos(p.startRow, p.startCol, p.startChar, p.endRow, p.endCol, p.endChar);
      if (firstTokPos === null) firstTokPos = fpos;
      var s = p.startChar;
      var e = p.endChar;
      if (s > prev) pushSlot(prev, s, spaceTerm, null, null);
      pushSlot(s, e, tid, tk, fpos);
      prev = e;
    }
    if (prev < len) pushSlot(prev, len, spaceTerm, null, null);

    curPosToSlot = scratchPosToSlot;
    curSlotTerm = scratchSlotTerm;
    curSlotEnd = scratchSlotEnd;
    curLen = len;

    try {
      var tree = parser.parse(src);
      var errCur = tree.cursor();
      do {
        if (inst.idIsErr[errCur.type.id]) {
          var parseErr = new Error("LEZER_PARSE_ERROR");
          parseErr.lezerParseError = { from: errCur.from, to: errCur.to };
          throw parseErr;
        }
      } while (errCur.next());

      var lastPos = firstTokPos !== null ? firstTokPos.posAtStart() : (eofPos !== null ? eofPos : new FastPos(1, 0, 0, 1, 0, 0));
      var emptyAtLast = function() {
        return lastPos.endChar >= len && eofPos !== null ? eofPos : lastPos.posAtEnd();
      };
      var c = tree.cursor();
      var idIsSpace = inst.idIsSpace;
      var idIsNonterm = inst.idIsNonterm;
      var idMappedName = inst.idMappedName;
      var idWrapName = inst.idWrapName;

      function conv() {
        var typeId = c.type.id;
        if (idIsSpace[typeId]) return null;
        var name = idMappedName[typeId];
        if (!idIsNonterm[typeId]) {
          var sl = curPosToSlot[c.from];
          var pos = slotPos[sl];
          lastPos = pos;
          var tokObj = slotTok[sl];
          var val = tokObj && tokObj.value !== undefined ? tokObj.value : src.slice(c.from, c.to);
          return { name: name, value: val, pos: pos, kids: [] };
        }
        if (!c.firstChild()) {
          return { name: name, kids: [], pos: emptyAtLast() };
        }
        var kids = [];
        do {
          if (!idIsSpace[c.type.id]) {
            var kNode = conv();
            if (kNode !== null) kids.push(kNode);
          }
        } while (c.nextSibling());
        c.parent();
        if (kids.length === 0) {
          return { name: name, kids: [], pos: emptyAtLast() };
        }
        var wrapName = idWrapName[typeId];
        if (wrapName !== null) {
          var trailingComma = null;
          if (kids[kids.length - 1].name === "COMMA") trailingComma = kids.pop();
          var firstP = kids[0].pos;
          var lastP = kids[kids.length - 1].pos;
          var wPos = new FastPos(firstP.startRow, firstP.startCol, firstP.startChar, lastP.endRow, lastP.endCol, lastP.endChar);
          var wrapped = { name: wrapName, kids: kids, pos: wPos };
          kids = trailingComma !== null ? [wrapped, trailingComma] : [wrapped];
        }
        var a = kids[0].pos;
        var b = kids[kids.length - 1].pos;
        return { name: name, kids: kids, pos: new FastPos(a.startRow, a.startCol, a.startChar, b.endRow, b.endCol, b.endChar) };
      }
      return conv();
    } finally {
      for (var ri = 0; ri < touchedPositions.length; ri++) {
        scratchPosToSlot[touchedPositions[ri]] = -1;
      }
    }
  }

  return { parseToRnglr: parseToRnglr };
};
