define("pyret-base/js/static-lezer-parser", [], function() {
"use strict";
var __getOwnPropNames = Object.getOwnPropertyNames;
var __commonJS = (cb, mod) => function __require() {
  try {
    return mod || (0, cb[__getOwnPropNames(cb)[0]])((mod = { exports: {} }).exports, mod), mod.exports;
  } catch (e) {
    throw mod = 0, e;
  }
};

var require_dist = __commonJS({
  "node_modules/@lezer/common/dist/index.cjs"(exports2) {
    "use strict";
    var DefaultBufferLength = 1024;
    var nextPropID = 0;
    var Range = class {
      constructor(from, to) {
        this.from = from;
        this.to = to;
      }
    };
    var NodeProp = class {

      constructor(config = {}) {
        this.id = nextPropID++;
        this.perNode = !!config.perNode;
        this.deserialize = config.deserialize || (() => {
          throw new Error("This node type doesn't define a deserialize function");
        });
        this.combine = config.combine || null;
      }

      add(match) {
        if (this.perNode)
          throw new RangeError("Can't add per-node props to node types");
        if (typeof match != "function")
          match = NodeType.match(match);
        return (type) => {
          let result = match(type);
          return result === void 0 ? null : [this, result];
        };
      }
    };
    NodeProp.closedBy = new NodeProp({ deserialize: (str) => str.split(" ") });
    NodeProp.openedBy = new NodeProp({ deserialize: (str) => str.split(" ") });
    NodeProp.group = new NodeProp({ deserialize: (str) => str.split(" ") });
    NodeProp.isolate = new NodeProp({ deserialize: (value) => {
      if (value && value != "rtl" && value != "ltr" && value != "auto")
        throw new RangeError("Invalid value for isolate: " + value);
      return value || "auto";
    } });
    NodeProp.contextHash = new NodeProp({ perNode: true });
    NodeProp.lookAhead = new NodeProp({ perNode: true });
    NodeProp.mounted = new NodeProp({ perNode: true });
    var MountedTree = class {
      constructor(tree, overlay, parser2, bracketed = false) {
        this.tree = tree;
        this.overlay = overlay;
        this.parser = parser2;
        this.bracketed = bracketed;
      }

      static get(tree) {
        return tree && tree.props && tree.props[NodeProp.mounted.id];
      }
    };
    var noProps =  Object.create(null);
    var NodeType = class _NodeType {

      constructor(name, props, id, flags = 0) {
        this.name = name;
        this.props = props;
        this.id = id;
        this.flags = flags;
      }

      static define(spec) {
        let props = spec.props && spec.props.length ?  Object.create(null) : noProps;
        let flags = (spec.top ? 1 : 0) | (spec.skipped ? 2 : 0) | (spec.error ? 4 : 0) | (spec.name == null ? 8 : 0);
        let type = new _NodeType(spec.name || "", props, spec.id, flags);
        if (spec.props)
          for (let src of spec.props) {
            if (!Array.isArray(src))
              src = src(type);
            if (src) {
              if (src[0].perNode)
                throw new RangeError("Can't store a per-node prop on a node type");
              props[src[0].id] = src[1];
            }
          }
        return type;
      }

      prop(prop) {
        return this.props[prop.id];
      }

      get isTop() {
        return (this.flags & 1) > 0;
      }

      get isSkipped() {
        return (this.flags & 2) > 0;
      }

      get isError() {
        return (this.flags & 4) > 0;
      }

      get isAnonymous() {
        return (this.flags & 8) > 0;
      }

      is(name) {
        if (typeof name == "string") {
          if (this.name == name)
            return true;
          let group = this.prop(NodeProp.group);
          return group ? group.indexOf(name) > -1 : false;
        }
        return this.id == name;
      }

      static match(map) {
        let direct =  Object.create(null);
        for (let prop in map)
          for (let name of prop.split(" "))
            direct[name] = map[prop];
        return (node) => {
          for (let groups = node.prop(NodeProp.group), i = -1; i < (groups ? groups.length : 0); i++) {
            let found = direct[i < 0 ? node.name : groups[i]];
            if (found)
              return found;
          }
        };
      }
    };
    NodeType.none = new NodeType(
      "",
       Object.create(null),
      0,
      8

    );
    var NodeSet = class _NodeSet {

      constructor(types) {
        this.types = types;
        for (let i = 0; i < types.length; i++)
          if (types[i].id != i)
            throw new RangeError("Node type ids should correspond to array positions when creating a node set");
      }

      extend(...props) {
        let newTypes = [];
        for (let type of this.types) {
          let newProps = null;
          for (let source of props) {
            let add = source(type);
            if (add) {
              if (!newProps)
                newProps = Object.assign({}, type.props);
              let value = add[1], prop = add[0];
              if (prop.combine && prop.id in newProps)
                value = prop.combine(newProps[prop.id], value);
              newProps[prop.id] = value;
            }
          }
          newTypes.push(newProps ? new NodeType(type.name, newProps, type.id, type.flags) : type);
        }
        return new _NodeSet(newTypes);
      }
    };
    var CachedNode =  new WeakMap();
    var CachedInnerNode =  new WeakMap();
    exports2.IterMode = void 0;
    (function(IterMode) {
      IterMode[IterMode["ExcludeBuffers"] = 1] = "ExcludeBuffers";
      IterMode[IterMode["IncludeAnonymous"] = 2] = "IncludeAnonymous";
      IterMode[IterMode["IgnoreMounts"] = 4] = "IgnoreMounts";
      IterMode[IterMode["IgnoreOverlays"] = 8] = "IgnoreOverlays";
      IterMode[IterMode["EnterBracketed"] = 16] = "EnterBracketed";
    })(exports2.IterMode || (exports2.IterMode = {}));
    var Tree = class _Tree {

      constructor(type, children, positions, length, props) {
        this.type = type;
        this.children = children;
        this.positions = positions;
        this.length = length;
        this.props = null;
        if (props && props.length) {
          this.props =  Object.create(null);
          for (let [prop, value] of props)
            this.props[typeof prop == "number" ? prop : prop.id] = value;
        }
      }

      toString() {
        let mounted = MountedTree.get(this);
        if (mounted && !mounted.overlay)
          return mounted.tree.toString();
        let children = "";
        for (let ch of this.children) {
          let str = ch.toString();
          if (str) {
            if (children)
              children += ",";
            children += str;
          }
        }
        return !this.type.name ? children : (/\W/.test(this.type.name) && !this.type.isError ? JSON.stringify(this.type.name) : this.type.name) + (children.length ? "(" + children + ")" : "");
      }

      cursor(mode = 0) {
        return new TreeCursor(this.topNode, mode);
      }

      cursorAt(pos, side = 0, mode = 0) {
        let scope = CachedNode.get(this) || this.topNode;
        let cursor = new TreeCursor(scope);
        cursor.moveTo(pos, side);
        CachedNode.set(this, cursor._tree);
        return cursor;
      }

      get topNode() {
        return new TreeNode(this, 0, 0, null);
      }

      resolve(pos, side = 0) {
        let node = resolveNode(CachedNode.get(this) || this.topNode, pos, side, false);
        CachedNode.set(this, node);
        return node;
      }

      resolveInner(pos, side = 0) {
        let node = resolveNode(CachedInnerNode.get(this) || this.topNode, pos, side, true);
        CachedInnerNode.set(this, node);
        return node;
      }

      resolveStack(pos, side = 0) {
        return stackIterator(this, pos, side);
      }

      iterate(spec) {
        let { enter, leave, from = 0, to = this.length } = spec;
        let mode = spec.mode || 0, anon = (mode & exports2.IterMode.IncludeAnonymous) > 0;
        for (let c = this.cursor(mode | exports2.IterMode.IncludeAnonymous); ; ) {
          let entered = false;
          if (c.from <= to && c.to >= from && (!anon && c.type.isAnonymous || enter(c) !== false)) {
            if (c.firstChild())
              continue;
            entered = true;
          }
          for (; ; ) {
            if (entered && leave && (anon || !c.type.isAnonymous))
              leave(c);
            if (c.nextSibling())
              break;
            if (!c.parent())
              return;
            entered = true;
          }
        }
      }

      prop(prop) {
        return !prop.perNode ? this.type.prop(prop) : this.props ? this.props[prop.id] : void 0;
      }

      get propValues() {
        let result = [];
        if (this.props)
          for (let id in this.props)
            result.push([+id, this.props[id]]);
        return result;
      }

      balance(config = {}) {
        return this.children.length <= 8 ? this : balanceRange(NodeType.none, this.children, this.positions, 0, this.children.length, 0, this.length, (children, positions, length) => new _Tree(this.type, children, positions, length, this.propValues), config.makeTree || ((children, positions, length) => new _Tree(NodeType.none, children, positions, length)));
      }

      static build(data) {
        return buildTree(data);
      }
    };
    Tree.empty = new Tree(NodeType.none, [], [], 0);
    var FlatBufferCursor = class _FlatBufferCursor {
      constructor(buffer, index) {
        this.buffer = buffer;
        this.index = index;
      }
      get id() {
        return this.buffer[this.index - 4];
      }
      get start() {
        return this.buffer[this.index - 3];
      }
      get end() {
        return this.buffer[this.index - 2];
      }
      get size() {
        return this.buffer[this.index - 1];
      }
      get pos() {
        return this.index;
      }
      next() {
        this.index -= 4;
      }
      fork() {
        return new _FlatBufferCursor(this.buffer, this.index);
      }
    };
    var TreeBuffer = class _TreeBuffer {

      constructor(buffer, length, set) {
        this.buffer = buffer;
        this.length = length;
        this.set = set;
      }

      get type() {
        return NodeType.none;
      }

      toString() {
        let result = [];
        for (let index = 0; index < this.buffer.length; ) {
          result.push(this.childString(index));
          index = this.buffer[index + 3];
        }
        return result.join(",");
      }

      childString(index) {
        let id = this.buffer[index], endIndex = this.buffer[index + 3];
        let type = this.set.types[id], result = type.name;
        if (/\W/.test(result) && !type.isError)
          result = JSON.stringify(result);
        index += 4;
        if (endIndex == index)
          return result;
        let children = [];
        while (index < endIndex) {
          children.push(this.childString(index));
          index = this.buffer[index + 3];
        }
        return result + "(" + children.join(",") + ")";
      }

      findChild(startIndex, endIndex, dir, pos, side) {
        let { buffer } = this, pick = -1;
        for (let i = startIndex; i != endIndex; i = buffer[i + 3]) {
          if (checkSide(side, pos, buffer[i + 1], buffer[i + 2])) {
            pick = i;
            if (dir > 0)
              break;
          }
        }
        return pick;
      }

      slice(startI, endI, from) {
        let b = this.buffer;
        let copy = new Uint16Array(endI - startI), len = 0;
        for (let i = startI, j = 0; i < endI; ) {
          copy[j++] = b[i++];
          copy[j++] = b[i++] - from;
          let to = copy[j++] = b[i++] - from;
          copy[j++] = b[i++] - startI;
          len = Math.max(len, to);
        }
        return new _TreeBuffer(copy, len, this.set);
      }
    };
    function checkSide(side, pos, from, to) {
      switch (side) {
        case -2:
          return from < pos;
        case -1:
          return to >= pos && from < pos;
        case 0:
          return from < pos && to > pos;
        case 1:
          return from <= pos && to > pos;
        case 2:
          return to > pos;
        case 4:
          return true;
      }
    }
    function resolveNode(node, pos, side, overlays) {
      var _a;
      while (node.from == node.to || (side < 1 ? node.from >= pos : node.from > pos) || (side > -1 ? node.to <= pos : node.to < pos)) {
        let parent = !overlays && node instanceof TreeNode && node.index < 0 ? null : node.parent;
        if (!parent)
          return node;
        node = parent;
      }
      let mode = overlays ? 0 : exports2.IterMode.IgnoreOverlays;
      if (overlays)
        for (let scan = node, parent = scan.parent; parent; scan = parent, parent = scan.parent) {
          if (scan instanceof TreeNode && scan.index < 0 && ((_a = parent.enter(pos, side, mode)) === null || _a === void 0 ? void 0 : _a.from) != scan.from)
            node = parent;
        }
      for (; ; ) {
        let inner = node.enter(pos, side, mode);
        if (!inner)
          return node;
        node = inner;
      }
    }
    var BaseNode = class {
      cursor(mode = 0) {
        return new TreeCursor(this, mode);
      }
      getChild(type, before = null, after = null) {
        let r = getChildren(this, type, before, after);
        return r.length ? r[0] : null;
      }
      getChildren(type, before = null, after = null) {
        return getChildren(this, type, before, after);
      }
      resolve(pos, side = 0) {
        return resolveNode(this, pos, side, false);
      }
      resolveInner(pos, side = 0) {
        return resolveNode(this, pos, side, true);
      }
      matchContext(context) {
        return matchNodeContext(this.parent, context);
      }
      enterUnfinishedNodesBefore(pos) {
        let scan = this.childBefore(pos), node = this;
        while (scan) {
          let last = scan.lastChild;
          if (!last || last.to != scan.to)
            break;
          if (last.type.isError && last.from == last.to) {
            node = scan;
            scan = last.prevSibling;
          } else {
            scan = last;
          }
        }
        return node;
      }
      get node() {
        return this;
      }
      get next() {
        return this.parent;
      }
    };
    var TreeNode = class _TreeNode extends BaseNode {
      constructor(_tree, from, index, _parent) {
        super();
        this._tree = _tree;
        this.from = from;
        this.index = index;
        this._parent = _parent;
      }
      get type() {
        return this._tree.type;
      }
      get name() {
        return this._tree.type.name;
      }
      get to() {
        return this.from + this._tree.length;
      }
      nextChild(i, dir, pos, side, mode = 0) {
        for (let parent = this; ; ) {
          for (let { children, positions } = parent._tree, e = dir > 0 ? children.length : -1; i != e; i += dir) {
            let next = children[i], start = positions[i] + parent.from, mounted;
            if (!(mode & exports2.IterMode.EnterBracketed && next instanceof Tree && (mounted = MountedTree.get(next)) && !mounted.overlay && mounted.bracketed && pos >= start && pos <= start + next.length) && !checkSide(side, pos, start, start + next.length))
              continue;
            if (next instanceof TreeBuffer) {
              if (mode & exports2.IterMode.ExcludeBuffers)
                continue;
              let index = next.findChild(0, next.buffer.length, dir, pos - start, side);
              if (index > -1)
                return new BufferNode(new BufferContext(parent, next, i, start), null, index);
            } else if (mode & exports2.IterMode.IncludeAnonymous || (!next.type.isAnonymous || hasChild(next))) {
              let mounted2;
              if (!(mode & exports2.IterMode.IgnoreMounts) && (mounted2 = MountedTree.get(next)) && !mounted2.overlay)
                return new _TreeNode(mounted2.tree, start, i, parent);
              let inner = new _TreeNode(next, start, i, parent);
              return mode & exports2.IterMode.IncludeAnonymous || !inner.type.isAnonymous ? inner : inner.nextChild(dir < 0 ? next.children.length - 1 : 0, dir, pos, side, mode);
            }
          }
          if (mode & exports2.IterMode.IncludeAnonymous || !parent.type.isAnonymous)
            return null;
          if (parent.index >= 0)
            i = parent.index + dir;
          else
            i = dir < 0 ? -1 : parent._parent._tree.children.length;
          parent = parent._parent;
          if (!parent)
            return null;
        }
      }
      get firstChild() {
        return this.nextChild(
          0,
          1,
          0,
          4

        );
      }
      get lastChild() {
        return this.nextChild(
          this._tree.children.length - 1,
          -1,
          0,
          4

        );
      }
      childAfter(pos) {
        return this.nextChild(
          0,
          1,
          pos,
          2

        );
      }
      childBefore(pos) {
        return this.nextChild(
          this._tree.children.length - 1,
          -1,
          pos,
          -2

        );
      }
      prop(prop) {
        return this._tree.prop(prop);
      }
      enter(pos, side, mode = 0) {
        let mounted;
        if (!(mode & exports2.IterMode.IgnoreOverlays) && (mounted = MountedTree.get(this._tree)) && mounted.overlay) {
          let rPos = pos - this.from, enterBracketed = mode & exports2.IterMode.EnterBracketed && mounted.bracketed;
          for (let { from, to } of mounted.overlay) {
            if ((side > 0 || enterBracketed ? from <= rPos : from < rPos) && (side < 0 || enterBracketed ? to >= rPos : to > rPos))
              return new _TreeNode(mounted.tree, mounted.overlay[0].from + this.from, -1, this);
          }
        }
        return this.nextChild(0, 1, pos, side, mode);
      }
      nextSignificantParent() {
        let val = this;
        while (val.type.isAnonymous && val._parent)
          val = val._parent;
        return val;
      }
      get parent() {
        return this._parent ? this._parent.nextSignificantParent() : null;
      }
      get nextSibling() {
        return this._parent && this.index >= 0 ? this._parent.nextChild(
          this.index + 1,
          1,
          0,
          4

        ) : null;
      }
      get prevSibling() {
        return this._parent && this.index >= 0 ? this._parent.nextChild(
          this.index - 1,
          -1,
          0,
          4

        ) : null;
      }
      get tree() {
        return this._tree;
      }
      toTree() {
        return this._tree;
      }

      toString() {
        return this._tree.toString();
      }
    };
    function getChildren(node, type, before, after) {
      let cur = node.cursor(), result = [];
      if (!cur.firstChild())
        return result;
      if (before != null)
        for (let found = false; !found; ) {
          found = cur.type.is(before);
          if (!cur.nextSibling())
            return result;
        }
      for (; ; ) {
        if (after != null && cur.type.is(after))
          return result;
        if (cur.type.is(type))
          result.push(cur.node);
        if (!cur.nextSibling())
          return after == null ? result : [];
      }
    }
    function matchNodeContext(node, context, i = context.length - 1) {
      for (let p = node; i >= 0; p = p.parent) {
        if (!p)
          return false;
        if (!p.type.isAnonymous) {
          if (context[i] && context[i] != p.name)
            return false;
          i--;
        }
      }
      return true;
    }
    var BufferContext = class {
      constructor(parent, buffer, index, start) {
        this.parent = parent;
        this.buffer = buffer;
        this.index = index;
        this.start = start;
      }
    };
    var BufferNode = class _BufferNode extends BaseNode {
      get name() {
        return this.type.name;
      }
      get from() {
        return this.context.start + this.context.buffer.buffer[this.index + 1];
      }
      get to() {
        return this.context.start + this.context.buffer.buffer[this.index + 2];
      }
      constructor(context, _parent, index) {
        super();
        this.context = context;
        this._parent = _parent;
        this.index = index;
        this.type = context.buffer.set.types[context.buffer.buffer[index]];
      }
      child(dir, pos, side) {
        let { buffer } = this.context;
        let index = buffer.findChild(this.index + 4, buffer.buffer[this.index + 3], dir, pos - this.context.start, side);
        return index < 0 ? null : new _BufferNode(this.context, this, index);
      }
      get firstChild() {
        return this.child(
          1,
          0,
          4

        );
      }
      get lastChild() {
        return this.child(
          -1,
          0,
          4

        );
      }
      childAfter(pos) {
        return this.child(
          1,
          pos,
          2

        );
      }
      childBefore(pos) {
        return this.child(
          -1,
          pos,
          -2

        );
      }
      prop(prop) {
        return this.type.prop(prop);
      }
      enter(pos, side, mode = 0) {
        if (mode & exports2.IterMode.ExcludeBuffers)
          return null;
        let { buffer } = this.context;
        let index = buffer.findChild(this.index + 4, buffer.buffer[this.index + 3], side > 0 ? 1 : -1, pos - this.context.start, side);
        return index < 0 ? null : new _BufferNode(this.context, this, index);
      }
      get parent() {
        return this._parent || this.context.parent.nextSignificantParent();
      }
      externalSibling(dir) {
        return this._parent ? null : this.context.parent.nextChild(
          this.context.index + dir,
          dir,
          0,
          4

        );
      }
      get nextSibling() {
        let { buffer } = this.context;
        let after = buffer.buffer[this.index + 3];
        if (after < (this._parent ? buffer.buffer[this._parent.index + 3] : buffer.buffer.length))
          return new _BufferNode(this.context, this._parent, after);
        return this.externalSibling(1);
      }
      get prevSibling() {
        let { buffer } = this.context;
        let parentStart = this._parent ? this._parent.index + 4 : 0;
        if (this.index == parentStart)
          return this.externalSibling(-1);
        return new _BufferNode(this.context, this._parent, buffer.findChild(
          parentStart,
          this.index,
          -1,
          0,
          4

        ));
      }
      get tree() {
        return null;
      }
      toTree() {
        let children = [], positions = [];
        let { buffer } = this.context;
        let startI = this.index + 4, endI = buffer.buffer[this.index + 3];
        if (endI > startI) {
          let from = buffer.buffer[this.index + 1];
          children.push(buffer.slice(startI, endI, from));
          positions.push(0);
        }
        return new Tree(this.type, children, positions, this.to - this.from);
      }

      toString() {
        return this.context.buffer.childString(this.index);
      }
    };
    function iterStack(heads) {
      if (!heads.length)
        return null;
      let pick = 0, picked = heads[0];
      for (let i = 1; i < heads.length; i++) {
        let node = heads[i];
        if (node.from > picked.from || node.to < picked.to) {
          picked = node;
          pick = i;
        }
      }
      let next = picked instanceof TreeNode && picked.index < 0 ? null : picked.parent;
      let newHeads = heads.slice();
      if (next)
        newHeads[pick] = next;
      else
        newHeads.splice(pick, 1);
      return new StackIterator(newHeads, picked);
    }
    var StackIterator = class {
      constructor(heads, node) {
        this.heads = heads;
        this.node = node;
      }
      get next() {
        return iterStack(this.heads);
      }
    };
    function stackIterator(tree, pos, side) {
      let inner = tree.resolveInner(pos, side), layers = null;
      for (let scan = inner instanceof TreeNode ? inner : inner.context.parent; scan; scan = scan.parent) {
        if (scan.index < 0) {
          let parent = scan.parent;
          (layers || (layers = [inner])).push(parent.resolve(pos, side));
          scan = parent;
        } else {
          let mount = MountedTree.get(scan.tree);
          if (mount && mount.overlay && mount.overlay[0].from <= pos && mount.overlay[mount.overlay.length - 1].to >= pos) {
            let root = new TreeNode(mount.tree, mount.overlay[0].from + scan.from, -1, scan);
            (layers || (layers = [inner])).push(resolveNode(root, pos, side, false));
          }
        }
      }
      return layers ? iterStack(layers) : inner;
    }
    var TreeCursor = class {

      get name() {
        return this.type.name;
      }

      constructor(node, mode = 0) {
        this.buffer = null;
        this.stack = [];
        this.index = 0;
        this.bufferNode = null;
        this.mode = mode & ~exports2.IterMode.EnterBracketed;
        if (node instanceof TreeNode) {
          this.yieldNode(node);
        } else {
          this._tree = node.context.parent;
          this.buffer = node.context;
          for (let n = node._parent; n; n = n._parent)
            this.stack.unshift(n.index);
          this.bufferNode = node;
          this.yieldBuf(node.index);
        }
      }
      yieldNode(node) {
        if (!node)
          return false;
        this._tree = node;
        this.type = node.type;
        this.from = node.from;
        this.to = node.to;
        return true;
      }
      yieldBuf(index, type) {
        this.index = index;
        let { start, buffer } = this.buffer;
        this.type = type || buffer.set.types[buffer.buffer[index]];
        this.from = start + buffer.buffer[index + 1];
        this.to = start + buffer.buffer[index + 2];
        return true;
      }

      yield(node) {
        if (!node)
          return false;
        if (node instanceof TreeNode) {
          this.buffer = null;
          return this.yieldNode(node);
        }
        this.buffer = node.context;
        return this.yieldBuf(node.index, node.type);
      }

      toString() {
        return this.buffer ? this.buffer.buffer.childString(this.index) : this._tree.toString();
      }

      enterChild(dir, pos, side) {
        if (!this.buffer)
          return this.yield(this._tree.nextChild(dir < 0 ? this._tree._tree.children.length - 1 : 0, dir, pos, side, this.mode));
        let { buffer } = this.buffer;
        let index = buffer.findChild(this.index + 4, buffer.buffer[this.index + 3], dir, pos - this.buffer.start, side);
        if (index < 0)
          return false;
        this.stack.push(this.index);
        return this.yieldBuf(index);
      }

      firstChild() {
        return this.enterChild(
          1,
          0,
          4

        );
      }

      lastChild() {
        return this.enterChild(
          -1,
          0,
          4

        );
      }

      childAfter(pos) {
        return this.enterChild(
          1,
          pos,
          2

        );
      }

      childBefore(pos) {
        return this.enterChild(
          -1,
          pos,
          -2

        );
      }

      enter(pos, side, mode = this.mode) {
        if (!this.buffer)
          return this.yield(this._tree.enter(pos, side, mode));
        return mode & exports2.IterMode.ExcludeBuffers ? false : this.enterChild(1, pos, side);
      }

      parent() {
        if (!this.buffer)
          return this.yieldNode(this.mode & exports2.IterMode.IncludeAnonymous ? this._tree._parent : this._tree.parent);
        if (this.stack.length)
          return this.yieldBuf(this.stack.pop());
        let parent = this.mode & exports2.IterMode.IncludeAnonymous ? this.buffer.parent : this.buffer.parent.nextSignificantParent();
        this.buffer = null;
        return this.yieldNode(parent);
      }

      sibling(dir) {
        if (!this.buffer)
          return !this._tree._parent ? false : this.yield(this._tree.index < 0 ? null : this._tree._parent.nextChild(this._tree.index + dir, dir, 0, 4, this.mode));
        let { buffer } = this.buffer, d = this.stack.length - 1;
        if (dir < 0) {
          let parentStart = d < 0 ? 0 : this.stack[d] + 4;
          if (this.index != parentStart)
            return this.yieldBuf(buffer.findChild(
              parentStart,
              this.index,
              -1,
              0,
              4

            ));
        } else {
          let after = buffer.buffer[this.index + 3];
          if (after < (d < 0 ? buffer.buffer.length : buffer.buffer[this.stack[d] + 3]))
            return this.yieldBuf(after);
        }
        return d < 0 ? this.yield(this.buffer.parent.nextChild(this.buffer.index + dir, dir, 0, 4, this.mode)) : false;
      }

      nextSibling() {
        return this.sibling(1);
      }

      prevSibling() {
        return this.sibling(-1);
      }
      atLastNode(dir) {
        let index, parent, { buffer } = this;
        if (buffer) {
          if (dir > 0) {
            if (this.index < buffer.buffer.buffer.length)
              return false;
          } else {
            for (let i = 0; i < this.index; i++)
              if (buffer.buffer.buffer[i + 3] < this.index)
                return false;
          }
          ({ index, parent } = buffer);
        } else {
          ({ index, _parent: parent } = this._tree);
        }
        for (; parent; { index, _parent: parent } = parent) {
          if (index > -1)
            for (let i = index + dir, e = dir < 0 ? -1 : parent._tree.children.length; i != e; i += dir) {
              let child = parent._tree.children[i];
              if (this.mode & exports2.IterMode.IncludeAnonymous || child instanceof TreeBuffer || !child.type.isAnonymous || hasChild(child))
                return false;
            }
        }
        return true;
      }
      move(dir, enter) {
        if (enter && this.enterChild(
          dir,
          0,
          4

        ))
          return true;
        for (; ; ) {
          if (this.sibling(dir))
            return true;
          if (this.atLastNode(dir) || !this.parent())
            return false;
        }
      }

      next(enter = true) {
        return this.move(1, enter);
      }

      prev(enter = true) {
        return this.move(-1, enter);
      }

      moveTo(pos, side = 0) {
        while (this.from == this.to || (side < 1 ? this.from >= pos : this.from > pos) || (side > -1 ? this.to <= pos : this.to < pos))
          if (!this.parent())
            break;
        while (this.enterChild(1, pos, side)) {
        }
        return this;
      }

      get node() {
        if (!this.buffer)
          return this._tree;
        let cache = this.bufferNode, result = null, depth = 0;
        if (cache && cache.context == this.buffer) {
          scan: for (let index = this.index, d = this.stack.length; d >= 0; ) {
            for (let c = cache; c; c = c._parent)
              if (c.index == index) {
                if (index == this.index)
                  return c;
                result = c;
                depth = d + 1;
                break scan;
              }
            index = this.stack[--d];
          }
        }
        for (let i = depth; i < this.stack.length; i++)
          result = new BufferNode(this.buffer, result, this.stack[i]);
        return this.bufferNode = new BufferNode(this.buffer, result, this.index);
      }

      get tree() {
        return this.buffer ? null : this._tree._tree;
      }

      iterate(enter, leave) {
        for (let depth = 0; ; ) {
          let mustLeave = false;
          if (this.type.isAnonymous || enter(this) !== false) {
            if (this.firstChild()) {
              depth++;
              continue;
            }
            if (!this.type.isAnonymous)
              mustLeave = true;
          }
          for (; ; ) {
            if (mustLeave && leave)
              leave(this);
            mustLeave = this.type.isAnonymous;
            if (!depth)
              return;
            if (this.nextSibling())
              break;
            this.parent();
            depth--;
            mustLeave = true;
          }
        }
      }

      matchContext(context) {
        if (!this.buffer)
          return matchNodeContext(this.node.parent, context);
        let { buffer } = this.buffer, { types } = buffer.set;
        for (let i = context.length - 1, d = this.stack.length - 1; i >= 0; d--) {
          if (d < 0)
            return matchNodeContext(this._tree, context, i);
          let type = types[buffer.buffer[this.stack[d]]];
          if (!type.isAnonymous) {
            if (context[i] && context[i] != type.name)
              return false;
            i--;
          }
        }
        return true;
      }
    };
    function hasChild(tree) {
      return tree.children.some((ch) => ch instanceof TreeBuffer || !ch.type.isAnonymous || hasChild(ch));
    }
    function buildTree(data) {
      var _a;
      let { buffer, nodeSet, maxBufferLength = DefaultBufferLength, reused = [], minRepeatType = nodeSet.types.length } = data;
      let cursor = Array.isArray(buffer) ? new FlatBufferCursor(buffer, buffer.length) : buffer;
      let types = nodeSet.types;
      let contextHash = 0, lookAhead = 0;
      function takeNode(parentStart, minPos, children2, positions2, inRepeat, depth) {
        let { id, start, end, size } = cursor;
        let lookAheadAtStart = lookAhead, contextAtStart = contextHash;
        if (size < 0) {
          cursor.next();
          if (size == -1) {
            let node2 = reused[id];
            children2.push(node2);
            positions2.push(start - parentStart);
            return;
          } else if (size == -3) {
            contextHash = id;
            return;
          } else if (size == -4) {
            lookAhead = id;
            return;
          } else {
            throw new RangeError(`Unrecognized record size: ${size}`);
          }
        }
        let type = types[id], node, buffer2;
        let startPos = start - parentStart;
        if (end - start <= maxBufferLength && (buffer2 = findBufferSize(cursor.pos - minPos, inRepeat))) {
          let data2 = new Uint16Array(buffer2.size - buffer2.skip);
          let endPos = cursor.pos - buffer2.size, index = data2.length;
          while (cursor.pos > endPos)
            index = copyToBuffer(buffer2.start, data2, index);
          node = new TreeBuffer(data2, end - buffer2.start, nodeSet);
          startPos = buffer2.start - parentStart;
        } else {
          let endPos = cursor.pos - size;
          cursor.next();
          let localChildren = [], localPositions = [];
          let localInRepeat = id >= minRepeatType ? id : -1;
          let lastGroup = 0, lastEnd = end;
          while (cursor.pos > endPos) {
            if (localInRepeat >= 0 && cursor.id == localInRepeat && cursor.size >= 0) {
              if (cursor.end <= lastEnd - maxBufferLength) {
                makeRepeatLeaf(localChildren, localPositions, start, lastGroup, cursor.end, lastEnd, localInRepeat, lookAheadAtStart, contextAtStart);
                lastGroup = localChildren.length;
                lastEnd = cursor.end;
              }
              cursor.next();
            } else if (depth > 2500) {
              takeFlatNode(start, endPos, localChildren, localPositions);
            } else {
              takeNode(start, endPos, localChildren, localPositions, localInRepeat, depth + 1);
            }
          }
          if (localInRepeat >= 0 && lastGroup > 0 && lastGroup < localChildren.length)
            makeRepeatLeaf(localChildren, localPositions, start, lastGroup, start, lastEnd, localInRepeat, lookAheadAtStart, contextAtStart);
          localChildren.reverse();
          localPositions.reverse();
          if (localInRepeat > -1 && lastGroup > 0) {
            let make = makeBalanced(type, contextAtStart);
            node = balanceRange(type, localChildren, localPositions, 0, localChildren.length, 0, end - start, make, make);
          } else {
            node = makeTree(type, localChildren, localPositions, end - start, lookAheadAtStart - end, contextAtStart);
          }
        }
        children2.push(node);
        positions2.push(startPos);
      }
      function takeFlatNode(parentStart, minPos, children2, positions2) {
        let nodes = [];
        let nodeCount = 0, stopAt = -1;
        while (cursor.pos > minPos) {
          let { id, start, end, size } = cursor;
          if (size > 4) {
            cursor.next();
          } else if (stopAt > -1 && start < stopAt) {
            break;
          } else {
            if (stopAt < 0)
              stopAt = end - maxBufferLength;
            nodes.push(id, start, end);
            nodeCount++;
            cursor.next();
          }
        }
        if (nodeCount) {
          let buffer2 = new Uint16Array(nodeCount * 4);
          let start = nodes[nodes.length - 2];
          for (let i = nodes.length - 3, j = 0; i >= 0; i -= 3) {
            buffer2[j++] = nodes[i];
            buffer2[j++] = nodes[i + 1] - start;
            buffer2[j++] = nodes[i + 2] - start;
            buffer2[j++] = j;
          }
          children2.push(new TreeBuffer(buffer2, nodes[2] - start, nodeSet));
          positions2.push(start - parentStart);
        }
      }
      function makeBalanced(type, contextHash2) {
        return (children2, positions2, length2) => {
          let lookAhead2 = 0, lastI = children2.length - 1, last, lookAheadProp;
          if (lastI >= 0 && (last = children2[lastI]) instanceof Tree) {
            if (!lastI && last.type == type && last.length == length2)
              return last;
            if (lookAheadProp = last.prop(NodeProp.lookAhead))
              lookAhead2 = positions2[lastI] + last.length + lookAheadProp;
          }
          return makeTree(type, children2, positions2, length2, lookAhead2, contextHash2);
        };
      }
      function makeRepeatLeaf(children2, positions2, base, i, from, to, type, lookAhead2, contextHash2) {
        let localChildren = [], localPositions = [];
        while (children2.length > i) {
          localChildren.push(children2.pop());
          localPositions.push(positions2.pop() + base - from);
        }
        children2.push(makeTree(nodeSet.types[type], localChildren, localPositions, to - from, lookAhead2 - to, contextHash2));
        positions2.push(from - base);
      }
      function makeTree(type, children2, positions2, length2, lookAhead2, contextHash2, props) {
        if (contextHash2) {
          let pair = [NodeProp.contextHash, contextHash2];
          props = props ? [pair].concat(props) : [pair];
        }
        if (lookAhead2 > 25) {
          let pair = [NodeProp.lookAhead, lookAhead2];
          props = props ? [pair].concat(props) : [pair];
        }
        return new Tree(type, children2, positions2, length2, props);
      }
      function findBufferSize(maxSize, inRepeat) {
        let fork = cursor.fork();
        let size = 0, start = 0, skip = 0, minStart = fork.end - maxBufferLength;
        let result = { size: 0, start: 0, skip: 0 };
        scan: for (let minPos = fork.pos - maxSize; fork.pos > minPos; ) {
          let nodeSize2 = fork.size;
          if (fork.id == inRepeat && nodeSize2 >= 0) {
            result.size = size;
            result.start = start;
            result.skip = skip;
            skip += 4;
            size += 4;
            fork.next();
            continue;
          }
          let startPos = fork.pos - nodeSize2;
          if (nodeSize2 < 0 || startPos < minPos || fork.start < minStart)
            break;
          let localSkipped = fork.id >= minRepeatType ? 4 : 0;
          let nodeStart = fork.start;
          fork.next();
          while (fork.pos > startPos) {
            if (fork.size < 0) {
              if (fork.size == -3 || fork.size == -4)
                localSkipped += 4;
              else
                break scan;
            } else if (fork.id >= minRepeatType) {
              localSkipped += 4;
            }
            fork.next();
          }
          start = nodeStart;
          size += nodeSize2;
          skip += localSkipped;
        }
        if (inRepeat < 0 || size == maxSize) {
          result.size = size;
          result.start = start;
          result.skip = skip;
        }
        return result.size > 4 ? result : void 0;
      }
      function copyToBuffer(bufferStart, buffer2, index) {
        let { id, start, end, size } = cursor;
        cursor.next();
        if (size >= 0 && id < minRepeatType) {
          let startIndex = index;
          if (size > 4) {
            let endPos = cursor.pos - (size - 4);
            while (cursor.pos > endPos)
              index = copyToBuffer(bufferStart, buffer2, index);
          }
          buffer2[--index] = startIndex;
          buffer2[--index] = end - bufferStart;
          buffer2[--index] = start - bufferStart;
          buffer2[--index] = id;
        } else if (size == -3) {
          contextHash = id;
        } else if (size == -4) {
          lookAhead = id;
        }
        return index;
      }
      let children = [], positions = [];
      while (cursor.pos > 0)
        takeNode(data.start || 0, data.bufferStart || 0, children, positions, -1, 0);
      let length = (_a = data.length) !== null && _a !== void 0 ? _a : children.length ? positions[0] + children[0].length : 0;
      return new Tree(types[data.topID], children.reverse(), positions.reverse(), length);
    }
    var nodeSizeCache =  new WeakMap();
    function nodeSize(balanceType, node) {
      if (!balanceType.isAnonymous || node instanceof TreeBuffer || node.type != balanceType)
        return 1;
      let size = nodeSizeCache.get(node);
      if (size == null) {
        size = 1;
        for (let child of node.children) {
          if (child.type != balanceType || !(child instanceof Tree)) {
            size = 1;
            break;
          }
          size += nodeSize(balanceType, child);
        }
        nodeSizeCache.set(node, size);
      }
      return size;
    }
    function balanceRange(balanceType, children, positions, from, to, start, length, mkTop, mkTree) {
      let total = 0;
      for (let i = from; i < to; i++)
        total += nodeSize(balanceType, children[i]);
      let maxChild = Math.ceil(
        total * 1.5 / 8

      );
      let localChildren = [], localPositions = [];
      function divide(children2, positions2, from2, to2, offset) {
        for (let i = from2; i < to2; ) {
          let groupFrom = i, groupStart = positions2[i], groupSize = nodeSize(balanceType, children2[i]);
          i++;
          for (; i < to2; i++) {
            let nextSize = nodeSize(balanceType, children2[i]);
            if (groupSize + nextSize >= maxChild)
              break;
            groupSize += nextSize;
          }
          if (i == groupFrom + 1) {
            if (groupSize > maxChild) {
              let only = children2[groupFrom];
              divide(only.children, only.positions, 0, only.children.length, positions2[groupFrom] + offset);
              continue;
            }
            localChildren.push(children2[groupFrom]);
          } else {
            let length2 = positions2[i - 1] + children2[i - 1].length - groupStart;
            localChildren.push(balanceRange(balanceType, children2, positions2, groupFrom, i, groupStart, length2, null, mkTree));
          }
          localPositions.push(groupStart + offset - start);
        }
      }
      divide(children, positions, from, to, 0);
      return (mkTop || mkTree)(localChildren, localPositions, length);
    }
    var NodeWeakMap = class {
      constructor() {
        this.map =  new WeakMap();
      }
      setBuffer(buffer, index, value) {
        let inner = this.map.get(buffer);
        if (!inner)
          this.map.set(buffer, inner =  new Map());
        inner.set(index, value);
      }
      getBuffer(buffer, index) {
        let inner = this.map.get(buffer);
        return inner && inner.get(index);
      }

      set(node, value) {
        if (node instanceof BufferNode)
          this.setBuffer(node.context.buffer, node.index, value);
        else if (node instanceof TreeNode)
          this.map.set(node.tree, value);
      }

      get(node) {
        return node instanceof BufferNode ? this.getBuffer(node.context.buffer, node.index) : node instanceof TreeNode ? this.map.get(node.tree) : void 0;
      }

      cursorSet(cursor, value) {
        if (cursor.buffer)
          this.setBuffer(cursor.buffer.buffer, cursor.index, value);
        else
          this.map.set(cursor.tree, value);
      }

      cursorGet(cursor) {
        return cursor.buffer ? this.getBuffer(cursor.buffer.buffer, cursor.index) : this.map.get(cursor.tree);
      }
    };
    var TreeFragment = class _TreeFragment {

      constructor(from, to, tree, offset, openStart = false, openEnd = false) {
        this.from = from;
        this.to = to;
        this.tree = tree;
        this.offset = offset;
        this.open = (openStart ? 1 : 0) | (openEnd ? 2 : 0);
      }

      get openStart() {
        return (this.open & 1) > 0;
      }

      get openEnd() {
        return (this.open & 2) > 0;
      }

      static addTree(tree, fragments = [], partial = false) {
        let result = [new _TreeFragment(0, tree.length, tree, 0, false, partial)];
        for (let f of fragments)
          if (f.to > tree.length)
            result.push(f);
        return result;
      }

      static applyChanges(fragments, changes, minGap = 128) {
        if (!changes.length)
          return fragments;
        let result = [];
        let fI = 1, nextF = fragments.length ? fragments[0] : null;
        for (let cI = 0, pos = 0, off = 0; ; cI++) {
          let nextC = cI < changes.length ? changes[cI] : null;
          let nextPos = nextC ? nextC.fromA : 1e9;
          if (nextPos - pos >= minGap)
            while (nextF && nextF.from < nextPos) {
              let cut = nextF;
              if (pos >= cut.from || nextPos <= cut.to || off) {
                let fFrom = Math.max(cut.from, pos) - off, fTo = Math.min(cut.to, nextPos) - off;
                cut = fFrom >= fTo ? null : new _TreeFragment(fFrom, fTo, cut.tree, cut.offset + off, cI > 0, !!nextC);
              }
              if (cut)
                result.push(cut);
              if (nextF.to > nextPos)
                break;
              nextF = fI < fragments.length ? fragments[fI++] : null;
            }
          if (!nextC)
            break;
          pos = nextC.toA;
          off = nextC.toA - nextC.toB;
        }
        return result;
      }
    };
    var Parser = class {

      startParse(input, fragments, ranges) {
        if (typeof input == "string")
          input = new StringInput(input);
        ranges = !ranges ? [new Range(0, input.length)] : ranges.length ? ranges.map((r) => new Range(r.from, r.to)) : [new Range(0, 0)];
        return this.createParse(input, fragments || [], ranges);
      }

      parse(input, fragments, ranges) {
        let parse = this.startParse(input, fragments, ranges);
        for (; ; ) {
          let done = parse.advance();
          if (done)
            return done;
        }
      }
    };
    var StringInput = class {
      constructor(string) {
        this.string = string;
      }
      get length() {
        return this.string.length;
      }
      chunk(from) {
        return this.string.slice(from);
      }
      get lineChunks() {
        return false;
      }
      read(from, to) {
        return this.string.slice(from, to);
      }
    };
    function parseMixed(nest) {
      return (parse, input, fragments, ranges) => new MixedParse(parse, nest, input, fragments, ranges);
    }
    var InnerParse = class {
      constructor(parser2, parse, overlay, bracketed, target, from) {
        this.parser = parser2;
        this.parse = parse;
        this.overlay = overlay;
        this.bracketed = bracketed;
        this.target = target;
        this.from = from;
      }
    };
    function checkRanges(ranges) {
      if (!ranges.length || ranges.some((r) => r.from >= r.to))
        throw new RangeError("Invalid inner parse ranges given: " + JSON.stringify(ranges));
    }
    var ActiveOverlay = class {
      constructor(parser2, predicate, mounts, index, start, bracketed, target, prev) {
        this.parser = parser2;
        this.predicate = predicate;
        this.mounts = mounts;
        this.index = index;
        this.start = start;
        this.bracketed = bracketed;
        this.target = target;
        this.prev = prev;
        this.depth = 0;
        this.ranges = [];
      }
    };
    var stoppedInner = new NodeProp({ perNode: true });
    var MixedParse = class {
      constructor(base, nest, input, fragments, ranges) {
        this.nest = nest;
        this.input = input;
        this.fragments = fragments;
        this.ranges = ranges;
        this.inner = [];
        this.innerDone = 0;
        this.baseTree = null;
        this.stoppedAt = null;
        this.baseParse = base;
      }
      advance() {
        if (this.baseParse) {
          let done2 = this.baseParse.advance();
          if (!done2)
            return null;
          this.baseParse = null;
          this.baseTree = done2;
          this.startInner();
          if (this.stoppedAt != null)
            for (let inner2 of this.inner)
              inner2.parse.stopAt(this.stoppedAt);
        }
        if (this.innerDone == this.inner.length) {
          let result = this.baseTree;
          if (this.stoppedAt != null)
            result = new Tree(result.type, result.children, result.positions, result.length, result.propValues.concat([[stoppedInner, this.stoppedAt]]));
          return result;
        }
        let inner = this.inner[this.innerDone], done = inner.parse.advance();
        if (done) {
          this.innerDone++;
          let props = Object.assign( Object.create(null), inner.target.props);
          props[NodeProp.mounted.id] = new MountedTree(done, inner.overlay, inner.parser, inner.bracketed);
          inner.target.props = props;
        }
        return null;
      }
      get parsedPos() {
        if (this.baseParse)
          return 0;
        let pos = this.input.length;
        for (let i = this.innerDone; i < this.inner.length; i++) {
          if (this.inner[i].from < pos)
            pos = Math.min(pos, this.inner[i].parse.parsedPos);
        }
        return pos;
      }
      stopAt(pos) {
        this.stoppedAt = pos;
        if (this.baseParse)
          this.baseParse.stopAt(pos);
        else
          for (let i = this.innerDone; i < this.inner.length; i++)
            this.inner[i].parse.stopAt(pos);
      }
      startInner() {
        let fragmentCursor = new FragmentCursor(this.fragments);
        let overlay = null;
        let covered = null;
        let cursor = new TreeCursor(new TreeNode(this.baseTree, this.ranges[0].from, 0, null), exports2.IterMode.IncludeAnonymous | exports2.IterMode.IgnoreMounts);
        scan: for (let nest, isCovered; ; ) {
          let enter = true, range;
          if (this.stoppedAt != null && cursor.from >= this.stoppedAt) {
            enter = false;
          } else if (fragmentCursor.hasNode(cursor)) {
            if (overlay) {
              let match = overlay.mounts.find((m) => m.frag.from <= cursor.from && m.frag.to >= cursor.to && m.mount.overlay);
              if (match)
                for (let r of match.mount.overlay) {
                  let from = r.from + match.pos, to = r.to + match.pos;
                  if (from >= cursor.from && to <= cursor.to && !overlay.ranges.some((r2) => r2.from < to && r2.to > from))
                    overlay.ranges.push({ from, to });
                }
            }
            enter = false;
          } else if (covered && (isCovered = checkCover(covered.ranges, cursor.from, cursor.to))) {
            enter = isCovered != 2;
          } else if (!cursor.type.isAnonymous && (nest = this.nest(cursor, this.input)) && (cursor.from < cursor.to || !nest.overlay)) {
            if (!cursor.tree) {
              materialize(cursor);
              if (overlay)
                overlay.depth++;
              if (covered)
                covered.depth++;
            }
            let oldMounts = fragmentCursor.findMounts(cursor.from, nest.parser);
            if (typeof nest.overlay == "function") {
              overlay = new ActiveOverlay(nest.parser, nest.overlay, oldMounts, this.inner.length, cursor.from, !!nest.bracketed, cursor.tree, overlay);
            } else {
              let ranges = punchRanges(this.ranges, nest.overlay || (cursor.from < cursor.to ? [new Range(cursor.from, cursor.to)] : []));
              if (ranges.length)
                checkRanges(ranges);
              if (ranges.length || !nest.overlay)
                this.inner.push(new InnerParse(nest.parser, ranges.length ? nest.parser.startParse(this.input, enterFragments(oldMounts, ranges), ranges) : nest.parser.startParse(""), nest.overlay ? nest.overlay.map((r) => new Range(r.from - cursor.from, r.to - cursor.from)) : null, !!nest.bracketed, cursor.tree, ranges.length ? ranges[0].from : cursor.from));
              if (!nest.overlay)
                enter = false;
              else if (ranges.length)
                covered = { ranges, depth: 0, prev: covered };
            }
          } else if (overlay && (range = overlay.predicate(cursor))) {
            if (range === true)
              range = new Range(cursor.from, cursor.to);
            if (range.from < range.to) {
              let last = overlay.ranges.length - 1;
              if (last >= 0 && overlay.ranges[last].to == range.from)
                overlay.ranges[last] = { from: overlay.ranges[last].from, to: range.to };
              else
                overlay.ranges.push(range);
            }
          }
          if (enter && cursor.firstChild()) {
            if (overlay)
              overlay.depth++;
            if (covered)
              covered.depth++;
          } else {
            for (; ; ) {
              if (cursor.nextSibling())
                break;
              if (!cursor.parent())
                break scan;
              if (overlay && !--overlay.depth) {
                let ranges = punchRanges(this.ranges, overlay.ranges);
                if (ranges.length) {
                  checkRanges(ranges);
                  this.inner.splice(overlay.index, 0, new InnerParse(overlay.parser, overlay.parser.startParse(this.input, enterFragments(overlay.mounts, ranges), ranges), overlay.ranges.map((r) => new Range(r.from - overlay.start, r.to - overlay.start)), overlay.bracketed, overlay.target, ranges[0].from));
                }
                overlay = overlay.prev;
              }
              if (covered && !--covered.depth)
                covered = covered.prev;
            }
          }
        }
      }
    };
    function checkCover(covered, from, to) {
      for (let range of covered) {
        if (range.from >= to)
          break;
        if (range.to > from)
          return range.from <= from && range.to >= to ? 2 : 1;
      }
      return 0;
    }
    function sliceBuf(buf, startI, endI, nodes, positions, off) {
      if (startI < endI) {
        let from = buf.buffer[startI + 1];
        nodes.push(buf.slice(startI, endI, from));
        positions.push(from - off);
      }
    }
    function materialize(cursor) {
      let { node } = cursor, stack = [];
      let buffer = node.context.buffer;
      do {
        stack.push(cursor.index);
        cursor.parent();
      } while (!cursor.tree);
      let base = cursor.tree, i = base.children.indexOf(buffer);
      let buf = base.children[i], b = buf.buffer, newStack = [i];
      function split(startI, endI, type, innerOffset, length, stackPos) {
        let targetI = stack[stackPos];
        let children = [], positions = [];
        sliceBuf(buf, startI, targetI, children, positions, innerOffset);
        let from = b[targetI + 1], to = b[targetI + 2];
        newStack.push(children.length);
        let child = stackPos ? split(targetI + 4, b[targetI + 3], buf.set.types[b[targetI]], from, to - from, stackPos - 1) : node.toTree();
        children.push(child);
        positions.push(from - innerOffset);
        sliceBuf(buf, b[targetI + 3], endI, children, positions, innerOffset);
        return new Tree(type, children, positions, length);
      }
      base.children[i] = split(0, b.length, NodeType.none, 0, buf.length, stack.length - 1);
      for (let index of newStack) {
        let tree = cursor.tree.children[index], pos = cursor.tree.positions[index];
        cursor.yield(new TreeNode(tree, pos + cursor.from, index, cursor._tree));
      }
    }
    var StructureCursor = class {
      constructor(root, offset) {
        this.offset = offset;
        this.done = false;
        this.cursor = root.cursor(exports2.IterMode.IncludeAnonymous | exports2.IterMode.IgnoreMounts);
      }

      moveTo(pos) {
        let { cursor } = this, p = pos - this.offset;
        while (!this.done && cursor.from < p) {
          if (cursor.to >= pos && cursor.enter(p, 1, exports2.IterMode.IgnoreOverlays | exports2.IterMode.ExcludeBuffers)) ;
          else if (cursor.to <= pos) {
            if (!cursor.next(false))
              this.done = true;
          } else {
            break;
          }
        }
      }
      hasNode(cursor) {
        this.moveTo(cursor.from);
        if (!this.done && this.cursor.from + this.offset == cursor.from && this.cursor.tree) {
          for (let tree = this.cursor.tree; ; ) {
            if (tree == cursor.tree)
              return true;
            if (tree.children.length && tree.positions[0] == 0 && tree.children[0] instanceof Tree)
              tree = tree.children[0];
            else
              break;
          }
        }
        return false;
      }
    };
    var FragmentCursor = class {
      constructor(fragments) {
        var _a;
        this.fragments = fragments;
        this.curTo = 0;
        this.fragI = 0;
        if (fragments.length) {
          let first = this.curFrag = fragments[0];
          this.curTo = (_a = first.tree.prop(stoppedInner)) !== null && _a !== void 0 ? _a : first.to;
          this.inner = new StructureCursor(first.tree, -first.offset);
        } else {
          this.curFrag = this.inner = null;
        }
      }
      hasNode(node) {
        while (this.curFrag && node.from >= this.curTo)
          this.nextFrag();
        return this.curFrag && this.curFrag.from <= node.from && this.curTo >= node.to && this.inner.hasNode(node);
      }
      nextFrag() {
        var _a;
        this.fragI++;
        if (this.fragI == this.fragments.length) {
          this.curFrag = this.inner = null;
        } else {
          let frag = this.curFrag = this.fragments[this.fragI];
          this.curTo = (_a = frag.tree.prop(stoppedInner)) !== null && _a !== void 0 ? _a : frag.to;
          this.inner = new StructureCursor(frag.tree, -frag.offset);
        }
      }
      findMounts(pos, parser2) {
        var _a;
        let result = [];
        if (this.inner) {
          this.inner.cursor.moveTo(pos, 1);
          for (let pos2 = this.inner.cursor.node; pos2; pos2 = pos2.parent) {
            let mount = (_a = pos2.tree) === null || _a === void 0 ? void 0 : _a.prop(NodeProp.mounted);
            if (mount && mount.parser == parser2) {
              for (let i = this.fragI; i < this.fragments.length; i++) {
                let frag = this.fragments[i];
                if (frag.from >= pos2.to)
                  break;
                if (frag.tree == this.curFrag.tree)
                  result.push({
                    frag,
                    pos: pos2.from - frag.offset,
                    mount
                  });
              }
            }
          }
        }
        return result;
      }
    };
    function punchRanges(outer, ranges) {
      let copy = null, current = ranges;
      for (let i = 1, j = 0; i < outer.length; i++) {
        let gapFrom = outer[i - 1].to, gapTo = outer[i].from;
        for (; j < current.length; j++) {
          let r = current[j];
          if (r.from >= gapTo)
            break;
          if (r.to <= gapFrom)
            continue;
          if (!copy)
            current = copy = ranges.slice();
          if (r.from < gapFrom) {
            copy[j] = new Range(r.from, gapFrom);
            if (r.to > gapTo)
              copy.splice(j + 1, 0, new Range(gapTo, r.to));
          } else if (r.to > gapTo) {
            copy[j--] = new Range(gapTo, r.to);
          } else {
            copy.splice(j--, 1);
          }
        }
      }
      return current;
    }
    function findCoverChanges(a, b, from, to) {
      let iA = 0, iB = 0, inA = false, inB = false, pos = -1e9;
      let result = [];
      for (; ; ) {
        let nextA = iA == a.length ? 1e9 : inA ? a[iA].to : a[iA].from;
        let nextB = iB == b.length ? 1e9 : inB ? b[iB].to : b[iB].from;
        if (inA != inB) {
          let start = Math.max(pos, from), end = Math.min(nextA, nextB, to);
          if (start < end)
            result.push(new Range(start, end));
        }
        pos = Math.min(nextA, nextB);
        if (pos == 1e9)
          break;
        if (nextA == pos) {
          if (!inA)
            inA = true;
          else {
            inA = false;
            iA++;
          }
        }
        if (nextB == pos) {
          if (!inB)
            inB = true;
          else {
            inB = false;
            iB++;
          }
        }
      }
      return result;
    }
    function enterFragments(mounts, ranges) {
      let result = [];
      for (let { pos, mount, frag } of mounts) {
        let startPos = pos + (mount.overlay ? mount.overlay[0].from : 0), endPos = startPos + mount.tree.length;
        let from = Math.max(frag.from, startPos), to = Math.min(frag.to, endPos);
        if (mount.overlay) {
          let overlay = mount.overlay.map((r) => new Range(r.from + pos, r.to + pos));
          let changes = findCoverChanges(ranges, overlay, from, to);
          for (let i = 0, pos2 = from; ; i++) {
            let last = i == changes.length, end = last ? to : changes[i].from;
            if (end > pos2)
              result.push(new TreeFragment(pos2, end, mount.tree, -startPos, frag.from >= pos2 || frag.openStart, frag.to <= end || frag.openEnd));
            if (last)
              break;
            pos2 = changes[i].to;
          }
        } else {
          result.push(new TreeFragment(from, to, mount.tree, -startPos, frag.from >= startPos || frag.openStart, frag.to <= endPos || frag.openEnd));
        }
      }
      return result;
    }
    exports2.DefaultBufferLength = DefaultBufferLength;
    exports2.MountedTree = MountedTree;
    exports2.NodeProp = NodeProp;
    exports2.NodeSet = NodeSet;
    exports2.NodeType = NodeType;
    exports2.NodeWeakMap = NodeWeakMap;
    exports2.Parser = Parser;
    exports2.Tree = Tree;
    exports2.TreeBuffer = TreeBuffer;
    exports2.TreeCursor = TreeCursor;
    exports2.TreeFragment = TreeFragment;
    exports2.parseMixed = parseMixed;
  }
});

var require_dist2 = __commonJS({
  "node_modules/@lezer/lr/dist/index.cjs"(exports2) {
    "use strict";
    var common = require_dist();
    var Stack = class _Stack {

      constructor(p, stack, state, reducePos, pos, score, buffer, bufferBase, curContext, lookAhead = 0, parent) {
        this.p = p;
        this.stack = stack;
        this.state = state;
        this.reducePos = reducePos;
        this.pos = pos;
        this.score = score;
        this.buffer = buffer;
        this.bufferBase = bufferBase;
        this.curContext = curContext;
        this.lookAhead = lookAhead;
        this.parent = parent;
      }

      toString() {
        return `[${this.stack.filter((_, i) => i % 3 == 0).concat(this.state)}]@${this.pos}${this.score ? "!" + this.score : ""}`;
      }

      static start(p, state, pos = 0) {
        let cx = p.parser.context;
        return new _Stack(p, [], state, pos, pos, 0, [], 0, cx ? new StackContext(cx, cx.start) : null, 0, null);
      }

      get context() {
        return this.curContext ? this.curContext.context : null;
      }

      pushState(state, start) {
        this.stack.push(this.state, start, this.bufferBase + this.buffer.length);
        this.state = state;
      }

      reduce(action) {
        var _a;
        let depth = action >> 19, type = action & 65535;
        let { parser: parser2 } = this.p;
        let lookaheadRecord = this.reducePos < this.pos - 25 && this.setLookAhead(this.pos);
        let dPrec = parser2.dynamicPrecedence(type);
        if (dPrec)
          this.score += dPrec;
        if (depth == 0) {
          if (type < parser2.minRepeatTerm && this.reducePos < this.pos)
            this.reducePos = this.pos;
          this.pushState(parser2.getGoto(this.state, type, true), this.reducePos);
          if (type < parser2.minRepeatTerm)
            this.storeNode(type, this.reducePos, this.reducePos, lookaheadRecord ? 8 : 4, true);
          this.reduceContext(type, this.reducePos);
          return;
        }
        let base = this.stack.length - (depth - 1) * 3 - (action & 262144 ? 6 : 0);
        let start = base ? this.stack[base - 2] : this.p.ranges[0].from;
        if (type < parser2.minRepeatTerm && start == this.reducePos && this.reducePos < this.pos)
          this.reducePos = this.pos;
        let size = this.reducePos - start;
        if (size >= 2e3 && !((_a = this.p.parser.nodeSet.types[type]) === null || _a === void 0 ? void 0 : _a.isAnonymous)) {
          if (start == this.p.lastBigReductionStart) {
            this.p.bigReductionCount++;
            this.p.lastBigReductionSize = size;
          } else if (this.p.lastBigReductionSize < size) {
            this.p.bigReductionCount = 1;
            this.p.lastBigReductionStart = start;
            this.p.lastBigReductionSize = size;
          }
        }
        let bufferBase = base ? this.stack[base - 1] : 0, count = this.bufferBase + this.buffer.length - bufferBase;
        if (type < parser2.minRepeatTerm || action & 131072) {
          let pos = parser2.stateFlag(
            this.state,
            1

          ) ? this.pos : this.reducePos;
          this.storeNode(type, start, pos, count + 4, true);
        }
        if (action & 262144) {
          this.state = this.stack[base];
        } else {
          let baseStateID = this.stack[base - 3];
          this.state = parser2.getGoto(baseStateID, type, true);
        }
        while (this.stack.length > base)
          this.stack.pop();
        this.reduceContext(type, start);
      }

      storeNode(term, start, end, size = 4, mustSink = false) {
        if (term == 0 && (!this.stack.length || this.stack[this.stack.length - 1] < this.buffer.length + this.bufferBase)) {
          let top = this.buffer.length;
          if (top > 0 && this.buffer[top - 4] == 0 && this.buffer[top - 1] > -1) {
            if (start == end)
              return;
            if (this.buffer[top - 2] >= start) {
              this.buffer[top - 2] = end;
              return;
            }
          }
        }
        if (!mustSink || this.pos == end) {
          this.buffer.push(term, start, end, size);
        } else {
          let index = this.buffer.length;
          if (index > 0 && (this.buffer[index - 4] != 0 || this.buffer[index - 1] < 0)) {
            let mustMove = false;
            for (let scan = index; scan > 0 && this.buffer[scan - 2] > end; scan -= 4) {
              if (this.buffer[scan - 1] >= 0) {
                mustMove = true;
                break;
              }
            }
            if (mustMove)
              while (index > 0 && this.buffer[index - 2] > end) {
                this.buffer[index] = this.buffer[index - 4];
                this.buffer[index + 1] = this.buffer[index - 3];
                this.buffer[index + 2] = this.buffer[index - 2];
                this.buffer[index + 3] = this.buffer[index - 1];
                index -= 4;
                if (size > 4)
                  size -= 4;
              }
          }
          this.buffer[index] = term;
          this.buffer[index + 1] = start;
          this.buffer[index + 2] = end;
          this.buffer[index + 3] = size;
        }
      }

      shift(action, type, start, end) {
        if (action & 131072) {
          this.pushState(action & 65535, this.pos);
        } else if ((action & 262144) == 0) {
          let nextState = action, { parser: parser2 } = this.p;
          this.pos = end;
          let skipped = parser2.stateFlag(
            nextState,
            1

          );
          if (!skipped && (end > start || type <= parser2.maxNode))
            this.reducePos = end;
          this.pushState(nextState, skipped ? start : Math.min(start, this.reducePos));
          this.shiftContext(type, start);
          if (type <= parser2.maxNode)
            this.buffer.push(type, start, end, 4);
        } else {
          this.pos = end;
          this.shiftContext(type, start);
          if (type <= this.p.parser.maxNode)
            this.buffer.push(type, start, end, 4);
        }
      }

      apply(action, next, nextStart, nextEnd) {
        if (action & 65536)
          this.reduce(action);
        else
          this.shift(action, next, nextStart, nextEnd);
      }

      useNode(value, next) {
        let index = this.p.reused.length - 1;
        if (index < 0 || this.p.reused[index] != value) {
          this.p.reused.push(value);
          index++;
        }
        let start = this.pos;
        this.reducePos = this.pos = start + value.length;
        this.pushState(next, start);
        this.buffer.push(
          index,
          start,
          this.reducePos,
          -1

        );
        if (this.curContext)
          this.updateContext(this.curContext.tracker.reuse(this.curContext.context, value, this, this.p.stream.reset(this.pos - value.length)));
      }

      split() {
        let parent = this;
        let off = parent.buffer.length;
        if (off && parent.buffer[off - 4] == 0)
          off -= 4;
        while (off > 0 && parent.buffer[off - 2] > parent.reducePos)
          off -= 4;
        let buffer = parent.buffer.slice(off), base = parent.bufferBase + off;
        while (parent && base == parent.bufferBase)
          parent = parent.parent;
        return new _Stack(this.p, this.stack.slice(), this.state, this.reducePos, this.pos, this.score, buffer, base, this.curContext, this.lookAhead, parent);
      }

      recoverByDelete(next, nextEnd) {
        let isNode = next <= this.p.parser.maxNode;
        if (isNode)
          this.storeNode(next, this.pos, nextEnd, 4);
        this.storeNode(0, this.pos, nextEnd, isNode ? 8 : 4);
        this.pos = this.reducePos = nextEnd;
        this.score -= 190;
      }

      canShift(term) {
        for (let sim = new SimulatedStack(this); ; ) {
          let action = this.p.parser.stateSlot(
            sim.state,
            4

          ) || this.p.parser.hasAction(sim.state, term);
          if (action == 0)
            return false;
          if ((action & 65536) == 0)
            return true;
          sim.reduce(action);
        }
      }

      recoverByInsert(next) {
        if (this.stack.length >= 300)
          return [];
        let nextStates = this.p.parser.nextStates(this.state);
        if (nextStates.length > 4 << 1 || this.stack.length >= 120) {
          let best = [];
          for (let i = 0, s; i < nextStates.length; i += 2) {
            if ((s = nextStates[i + 1]) != this.state && this.p.parser.hasAction(s, next))
              best.push(nextStates[i], s);
          }
          if (this.stack.length < 120)
            for (let i = 0; best.length < 4 << 1 && i < nextStates.length; i += 2) {
              let s = nextStates[i + 1];
              if (!best.some((v, i2) => i2 & 1 && v == s))
                best.push(nextStates[i], s);
            }
          nextStates = best;
        }
        let result = [];
        for (let i = 0; i < nextStates.length && result.length < 4; i += 2) {
          let s = nextStates[i + 1];
          if (s == this.state)
            continue;
          let stack = this.split();
          stack.pushState(s, this.pos);
          stack.storeNode(0, stack.pos, stack.pos, 4, true);
          stack.shiftContext(nextStates[i], this.pos);
          stack.reducePos = this.pos;
          stack.score -= 200;
          result.push(stack);
        }
        return result;
      }

      forceReduce() {
        let { parser: parser2 } = this.p;
        let reduce = parser2.stateSlot(
          this.state,
          5

        );
        if ((reduce & 65536) == 0)
          return false;
        if (!parser2.validAction(this.state, reduce)) {
          let depth = reduce >> 19, term = reduce & 65535;
          let target = this.stack.length - depth * 3;
          if (target < 0 || parser2.getGoto(this.stack[target], term, false) < 0) {
            let backup = this.findForcedReduction();
            if (backup == null)
              return false;
            reduce = backup;
          }
          this.storeNode(0, this.pos, this.pos, 4, true);
          this.score -= 100;
        }
        this.reducePos = this.pos;
        this.reduce(reduce);
        return true;
      }

      findForcedReduction() {
        let { parser: parser2 } = this.p, seen = [];
        let explore = (state, depth) => {
          if (seen.includes(state))
            return;
          seen.push(state);
          return parser2.allActions(state, (action) => {
            if (action & (262144 | 131072)) ;
            else if (action & 65536) {
              let rDepth = (action >> 19) - depth;
              if (rDepth > 1) {
                let term = action & 65535, target = this.stack.length - rDepth * 3;
                if (target >= 0 && parser2.getGoto(this.stack[target], term, false) >= 0)
                  return rDepth << 19 | 65536 | term;
              }
            } else {
              let found = explore(action, depth + 1);
              if (found != null)
                return found;
            }
          });
        };
        return explore(this.state, 0);
      }

      forceAll() {
        while (!this.p.parser.stateFlag(
          this.state,
          2

        )) {
          if (!this.forceReduce()) {
            this.storeNode(0, this.pos, this.pos, 4, true);
            break;
          }
        }
        return this;
      }

      get deadEnd() {
        if (this.stack.length != 3)
          return false;
        let { parser: parser2 } = this.p;
        return parser2.data[parser2.stateSlot(
          this.state,
          1

        )] == 65535 && !parser2.stateSlot(
          this.state,
          4

        );
      }

      restart() {
        this.storeNode(0, this.pos, this.pos, 4, true);
        this.state = this.stack[0];
        this.stack.length = 0;
      }

      sameState(other) {
        if (this.state != other.state || this.stack.length != other.stack.length)
          return false;
        for (let i = 0; i < this.stack.length; i += 3)
          if (this.stack[i] != other.stack[i])
            return false;
        return true;
      }

      get parser() {
        return this.p.parser;
      }

      dialectEnabled(dialectID) {
        return this.p.parser.dialect.flags[dialectID];
      }
      shiftContext(term, start) {
        if (this.curContext)
          this.updateContext(this.curContext.tracker.shift(this.curContext.context, term, this, this.p.stream.reset(start)));
      }
      reduceContext(term, start) {
        if (this.curContext)
          this.updateContext(this.curContext.tracker.reduce(this.curContext.context, term, this, this.p.stream.reset(start)));
      }

      emitContext() {
        let last = this.buffer.length - 1;
        if (last < 0 || this.buffer[last] != -3)
          this.buffer.push(this.curContext.hash, this.pos, this.pos, -3);
      }

      emitLookAhead() {
        let last = this.buffer.length - 1;
        if (last < 0 || this.buffer[last] != -4)
          this.buffer.push(this.lookAhead, this.pos, this.pos, -4);
      }
      updateContext(context) {
        if (context != this.curContext.context) {
          let newCx = new StackContext(this.curContext.tracker, context);
          if (newCx.hash != this.curContext.hash)
            this.emitContext();
          this.curContext = newCx;
        }
      }

      setLookAhead(lookAhead) {
        if (lookAhead <= this.lookAhead)
          return false;
        this.emitLookAhead();
        this.lookAhead = lookAhead;
        return true;
      }

      close() {
        if (this.curContext && this.curContext.tracker.strict)
          this.emitContext();
        if (this.lookAhead > 0)
          this.emitLookAhead();
      }
    };
    var StackContext = class {
      constructor(tracker, context) {
        this.tracker = tracker;
        this.context = context;
        this.hash = tracker.strict ? tracker.hash(context) : 0;
      }
    };
    var SimulatedStack = class {
      constructor(start) {
        this.start = start;
        this.state = start.state;
        this.stack = start.stack;
        this.base = this.stack.length;
      }
      reduce(action) {
        let term = action & 65535, depth = action >> 19;
        if (depth == 0) {
          if (this.stack == this.start.stack)
            this.stack = this.stack.slice();
          this.stack.push(this.state, 0, 0);
          this.base += 3;
        } else {
          this.base -= (depth - 1) * 3;
        }
        let goto = this.start.p.parser.getGoto(this.stack[this.base - 3], term, true);
        this.state = goto;
      }
    };
    var StackBufferCursor = class _StackBufferCursor {
      constructor(stack, pos, index) {
        this.stack = stack;
        this.pos = pos;
        this.index = index;
        this.buffer = stack.buffer;
        if (this.index == 0)
          this.maybeNext();
      }
      static create(stack, pos = stack.bufferBase + stack.buffer.length) {
        return new _StackBufferCursor(stack, pos, pos - stack.bufferBase);
      }
      maybeNext() {
        let next = this.stack.parent;
        if (next != null) {
          this.index = this.stack.bufferBase - next.bufferBase;
          this.stack = next;
          this.buffer = next.buffer;
        }
      }
      get id() {
        return this.buffer[this.index - 4];
      }
      get start() {
        return this.buffer[this.index - 3];
      }
      get end() {
        return this.buffer[this.index - 2];
      }
      get size() {
        return this.buffer[this.index - 1];
      }
      next() {
        this.index -= 4;
        this.pos -= 4;
        if (this.index == 0)
          this.maybeNext();
      }
      fork() {
        return new _StackBufferCursor(this.stack, this.pos, this.index);
      }
    };
    function decodeArray(input, Type = Uint16Array) {
      if (typeof input != "string")
        return input;
      let array = null;
      for (let pos = 0, out = 0; pos < input.length; ) {
        let value = 0;
        for (; ; ) {
          let next = input.charCodeAt(pos++), stop = false;
          if (next == 126) {
            value = 65535;
            break;
          }
          if (next >= 92)
            next--;
          if (next >= 34)
            next--;
          let digit = next - 32;
          if (digit >= 46) {
            digit -= 46;
            stop = true;
          }
          value += digit;
          if (stop)
            break;
          value *= 46;
        }
        if (array)
          array[out++] = value;
        else
          array = new Type(value);
      }
      return array;
    }
    var CachedToken = class {
      constructor() {
        this.start = -1;
        this.value = -1;
        this.end = -1;
        this.extended = -1;
        this.lookAhead = 0;
        this.mask = 0;
        this.context = 0;
      }
    };
    var nullToken = new CachedToken();
    var InputStream = class {

      constructor(input, ranges) {
        this.input = input;
        this.ranges = ranges;
        this.chunk = "";
        this.chunkOff = 0;
        this.chunk2 = "";
        this.chunk2Pos = 0;
        this.next = -1;
        this.token = nullToken;
        this.rangeIndex = 0;
        this.pos = this.chunkPos = ranges[0].from;
        this.range = ranges[0];
        this.end = ranges[ranges.length - 1].to;
        this.readNext();
      }

      resolveOffset(offset, assoc) {
        let range = this.range, index = this.rangeIndex;
        let pos = this.pos + offset;
        while (pos < range.from) {
          if (!index)
            return null;
          let next = this.ranges[--index];
          pos -= range.from - next.to;
          range = next;
        }
        while (assoc < 0 ? pos > range.to : pos >= range.to) {
          if (index == this.ranges.length - 1)
            return null;
          let next = this.ranges[++index];
          pos += next.from - range.to;
          range = next;
        }
        return pos;
      }

      clipPos(pos) {
        if (pos >= this.range.from && pos < this.range.to)
          return pos;
        for (let range of this.ranges)
          if (range.to > pos)
            return Math.max(pos, range.from);
        return this.end;
      }

      peek(offset) {
        let idx = this.chunkOff + offset, pos, result;
        if (idx >= 0 && idx < this.chunk.length) {
          pos = this.pos + offset;
          result = this.chunk.charCodeAt(idx);
        } else {
          let resolved = this.resolveOffset(offset, 1);
          if (resolved == null)
            return -1;
          pos = resolved;
          if (pos >= this.chunk2Pos && pos < this.chunk2Pos + this.chunk2.length) {
            result = this.chunk2.charCodeAt(pos - this.chunk2Pos);
          } else {
            let i = this.rangeIndex, range = this.range;
            while (range.to <= pos)
              range = this.ranges[++i];
            this.chunk2 = this.input.chunk(this.chunk2Pos = pos);
            if (pos + this.chunk2.length > range.to)
              this.chunk2 = this.chunk2.slice(0, range.to - pos);
            result = this.chunk2.charCodeAt(0);
          }
        }
        if (pos >= this.token.lookAhead)
          this.token.lookAhead = pos + 1;
        return result;
      }

      acceptToken(token, endOffset = 0) {
        let end = endOffset ? this.resolveOffset(endOffset, -1) : this.pos;
        if (end == null || end < this.token.start)
          throw new RangeError("Token end out of bounds");
        this.token.value = token;
        this.token.end = end;
      }

      acceptTokenTo(token, endPos) {
        this.token.value = token;
        this.token.end = endPos;
      }
      getChunk() {
        if (this.pos >= this.chunk2Pos && this.pos < this.chunk2Pos + this.chunk2.length) {
          let { chunk, chunkPos } = this;
          this.chunk = this.chunk2;
          this.chunkPos = this.chunk2Pos;
          this.chunk2 = chunk;
          this.chunk2Pos = chunkPos;
          this.chunkOff = this.pos - this.chunkPos;
        } else {
          this.chunk2 = this.chunk;
          this.chunk2Pos = this.chunkPos;
          let nextChunk = this.input.chunk(this.pos);
          let end = this.pos + nextChunk.length;
          this.chunk = end > this.range.to ? nextChunk.slice(0, this.range.to - this.pos) : nextChunk;
          this.chunkPos = this.pos;
          this.chunkOff = 0;
        }
      }
      readNext() {
        if (this.chunkOff >= this.chunk.length) {
          this.getChunk();
          if (this.chunkOff == this.chunk.length)
            return this.next = -1;
        }
        return this.next = this.chunk.charCodeAt(this.chunkOff);
      }

      advance(n = 1) {
        this.chunkOff += n;
        while (this.pos + n >= this.range.to) {
          if (this.rangeIndex == this.ranges.length - 1)
            return this.setDone();
          n -= this.range.to - this.pos;
          this.range = this.ranges[++this.rangeIndex];
          this.pos = this.range.from;
        }
        this.pos += n;
        if (this.pos >= this.token.lookAhead)
          this.token.lookAhead = this.pos + 1;
        return this.readNext();
      }
      setDone() {
        this.pos = this.chunkPos = this.end;
        this.range = this.ranges[this.rangeIndex = this.ranges.length - 1];
        this.chunk = "";
        return this.next = -1;
      }

      reset(pos, token) {
        if (token) {
          this.token = token;
          token.start = pos;
          token.lookAhead = pos + 1;
          token.value = token.extended = -1;
        } else {
          this.token = nullToken;
        }
        if (this.pos != pos) {
          this.pos = pos;
          if (pos == this.end) {
            this.setDone();
            return this;
          }
          while (pos < this.range.from)
            this.range = this.ranges[--this.rangeIndex];
          while (pos >= this.range.to)
            this.range = this.ranges[++this.rangeIndex];
          if (pos >= this.chunkPos && pos < this.chunkPos + this.chunk.length) {
            this.chunkOff = pos - this.chunkPos;
          } else {
            this.chunk = "";
            this.chunkOff = 0;
          }
          this.readNext();
        }
        return this;
      }

      read(from, to) {
        if (from >= this.chunkPos && to <= this.chunkPos + this.chunk.length)
          return this.chunk.slice(from - this.chunkPos, to - this.chunkPos);
        if (from >= this.chunk2Pos && to <= this.chunk2Pos + this.chunk2.length)
          return this.chunk2.slice(from - this.chunk2Pos, to - this.chunk2Pos);
        if (from >= this.range.from && to <= this.range.to)
          return this.input.read(from, to);
        let result = "";
        for (let r of this.ranges) {
          if (r.from >= to)
            break;
          if (r.to > from)
            result += this.input.read(Math.max(r.from, from), Math.min(r.to, to));
        }
        return result;
      }
    };
    var TokenGroup = class {
      constructor(data, id2) {
        this.data = data;
        this.id = id2;
      }
      token(input, stack) {
        let { parser: parser2 } = stack.p;
        readToken(this.data, input, stack, this.id, parser2.data, parser2.tokenPrecTable);
      }
    };
    TokenGroup.prototype.contextual = TokenGroup.prototype.fallback = TokenGroup.prototype.extend = false;
    var LocalTokenGroup = class {
      constructor(data, precTable, elseToken) {
        this.precTable = precTable;
        this.elseToken = elseToken;
        this.data = typeof data == "string" ? decodeArray(data) : data;
      }
      token(input, stack) {
        let start = input.pos, skipped = 0;
        for (; ; ) {
          let atEof = input.next < 0, nextPos = input.resolveOffset(1, 1);
          readToken(this.data, input, stack, 0, this.data, this.precTable);
          if (input.token.value > -1)
            break;
          if (this.elseToken == null)
            return;
          if (!atEof)
            skipped++;
          if (nextPos == null)
            break;
          input.reset(nextPos, input.token);
        }
        if (skipped) {
          input.reset(start, input.token);
          input.acceptToken(this.elseToken, skipped);
        }
      }
    };
    LocalTokenGroup.prototype.contextual = TokenGroup.prototype.fallback = TokenGroup.prototype.extend = false;
    var ExternalTokenizer2 = class {

      constructor(token, options = {}) {
        this.token = token;
        this.contextual = !!options.contextual;
        this.fallback = !!options.fallback;
        this.extend = !!options.extend;
      }
    };
    function readToken(data, input, stack, group, precTable, precOffset) {
      let state = 0, groupMask = 1 << group, { dialect } = stack.p.parser;
      scan: for (; ; ) {
        if ((groupMask & data[state]) == 0)
          break;
        let accEnd = data[state + 1];
        for (let i = state + 3; i < accEnd; i += 2)
          if ((data[i + 1] & groupMask) > 0) {
            let term = data[i];
            if (dialect.allows(term) && (input.token.value == -1 || input.token.value == term || overrides(term, input.token.value, precTable, precOffset))) {
              input.acceptToken(term);
              break;
            }
          }
        let next = input.next, low = 0, high = data[state + 2];
        if (input.next < 0 && high > low && data[accEnd + high * 3 - 3] == 65535) {
          state = data[accEnd + high * 3 - 1];
          continue scan;
        }
        for (; low < high; ) {
          let mid = low + high >> 1;
          let index = accEnd + mid + (mid << 1);
          let from = data[index], to = data[index + 1] || 65536;
          if (next < from)
            high = mid;
          else if (next >= to)
            low = mid + 1;
          else {
            state = data[index + 2];
            input.advance();
            continue scan;
          }
        }
        break;
      }
    }
    function findOffset(data, start, term) {
      for (let i = start, next; (next = data[i]) != 65535; i++)
        if (next == term)
          return i - start;
      return -1;
    }
    function overrides(token, prev, tableData, tableOffset) {
      let iPrev = findOffset(tableData, tableOffset, prev);
      return iPrev < 0 || findOffset(tableData, tableOffset, token) < iPrev;
    }
    var verbose = typeof process != "undefined" && process.env && /\bparse\b/.test(process.env.LOG);
    var stackIDs = null;
    function cutAt(tree, pos, side) {
      let cursor = tree.cursor(common.IterMode.IncludeAnonymous);
      cursor.moveTo(pos);
      for (; ; ) {
        if (!(side < 0 ? cursor.childBefore(pos) : cursor.childAfter(pos)))
          for (; ; ) {
            if ((side < 0 ? cursor.to < pos : cursor.from > pos) && !cursor.type.isError)
              return side < 0 ? Math.max(0, Math.min(
                cursor.to - 1,
                pos - 25

              )) : Math.min(tree.length, Math.max(
                cursor.from + 1,
                pos + 25

              ));
            if (side < 0 ? cursor.prevSibling() : cursor.nextSibling())
              break;
            if (!cursor.parent())
              return side < 0 ? 0 : tree.length;
          }
      }
    }
    var FragmentCursor = class {
      constructor(fragments, nodeSet) {
        this.fragments = fragments;
        this.nodeSet = nodeSet;
        this.i = 0;
        this.fragment = null;
        this.safeFrom = -1;
        this.safeTo = -1;
        this.trees = [];
        this.start = [];
        this.index = [];
        this.nextFragment();
      }
      nextFragment() {
        let fr = this.fragment = this.i == this.fragments.length ? null : this.fragments[this.i++];
        if (fr) {
          this.safeFrom = fr.openStart ? cutAt(fr.tree, fr.from + fr.offset, 1) - fr.offset : fr.from;
          this.safeTo = fr.openEnd ? cutAt(fr.tree, fr.to + fr.offset, -1) - fr.offset : fr.to;
          while (this.trees.length) {
            this.trees.pop();
            this.start.pop();
            this.index.pop();
          }
          this.trees.push(fr.tree);
          this.start.push(-fr.offset);
          this.index.push(0);
          this.nextStart = this.safeFrom;
        } else {
          this.nextStart = 1e9;
        }
      }

      nodeAt(pos) {
        if (pos < this.nextStart)
          return null;
        while (this.fragment && this.safeTo <= pos)
          this.nextFragment();
        if (!this.fragment)
          return null;
        for (; ; ) {
          let last = this.trees.length - 1;
          if (last < 0) {
            this.nextFragment();
            return null;
          }
          let top = this.trees[last], index = this.index[last];
          if (index == top.children.length) {
            this.trees.pop();
            this.start.pop();
            this.index.pop();
            continue;
          }
          let next = top.children[index];
          let start = this.start[last] + top.positions[index];
          if (start > pos) {
            this.nextStart = start;
            return null;
          }
          if (next instanceof common.Tree) {
            if (start == pos) {
              if (start < this.safeFrom)
                return null;
              let end = start + next.length;
              if (end <= this.safeTo) {
                let lookAhead = next.prop(common.NodeProp.lookAhead);
                if (!lookAhead || end + lookAhead < this.fragment.to)
                  return next;
              }
            }
            this.index[last]++;
            if (start + next.length >= Math.max(this.safeFrom, pos)) {
              this.trees.push(next);
              this.start.push(start);
              this.index.push(0);
            }
          } else {
            this.index[last]++;
            this.nextStart = start + next.length;
          }
        }
      }
    };
    var TokenCache = class {
      constructor(parser2, stream) {
        this.stream = stream;
        this.tokens = [];
        this.mainToken = null;
        this.actions = [];
        this.tokens = parser2.tokenizers.map((_) => new CachedToken());
      }
      getActions(stack) {
        let actionIndex = 0;
        let main = null;
        let { parser: parser2 } = stack.p, { tokenizers } = parser2;
        let mask = parser2.stateSlot(
          stack.state,
          3

        );
        let context = stack.curContext ? stack.curContext.hash : 0;
        let lookAhead = 0;
        for (let i = 0; i < tokenizers.length; i++) {
          if ((1 << i & mask) == 0)
            continue;
          let tokenizer = tokenizers[i], token = this.tokens[i];
          if (main && !tokenizer.fallback)
            continue;
          if (tokenizer.contextual || token.start != stack.pos || token.mask != mask || token.context != context) {
            this.updateCachedToken(token, tokenizer, stack);
            token.mask = mask;
            token.context = context;
          }
          if (token.lookAhead > token.end + 25)
            lookAhead = Math.max(token.lookAhead, lookAhead);
          if (token.value != 0) {
            let startIndex = actionIndex;
            if (token.extended > -1)
              actionIndex = this.addActions(stack, token.extended, token.end, actionIndex);
            actionIndex = this.addActions(stack, token.value, token.end, actionIndex);
            if (!tokenizer.extend) {
              main = token;
              if (actionIndex > startIndex)
                break;
            }
          }
        }
        while (this.actions.length > actionIndex)
          this.actions.pop();
        if (lookAhead)
          stack.setLookAhead(lookAhead);
        if (!main && stack.pos == this.stream.end) {
          main = new CachedToken();
          main.value = stack.p.parser.eofTerm;
          main.start = main.end = stack.pos;
          actionIndex = this.addActions(stack, main.value, main.end, actionIndex);
        }
        this.mainToken = main;
        return this.actions;
      }
      getMainToken(stack) {
        if (this.mainToken)
          return this.mainToken;
        let main = new CachedToken(), { pos, p } = stack;
        main.start = pos;
        main.end = Math.min(pos + 1, p.stream.end);
        main.value = pos == p.stream.end ? p.parser.eofTerm : 0;
        return main;
      }
      updateCachedToken(token, tokenizer, stack) {
        let start = this.stream.clipPos(stack.pos);
        tokenizer.token(this.stream.reset(start, token), stack);
        if (token.value > -1) {
          let { parser: parser2 } = stack.p;
          for (let i = 0; i < parser2.specialized.length; i++)
            if (parser2.specialized[i] == token.value) {
              let result = parser2.specializers[i](this.stream.read(token.start, token.end), stack);
              if (result >= 0 && stack.p.parser.dialect.allows(result >> 1)) {
                if ((result & 1) == 0)
                  token.value = result >> 1;
                else
                  token.extended = result >> 1;
                break;
              }
            }
        } else {
          token.value = 0;
          token.end = this.stream.clipPos(start + 1);
        }
      }
      putAction(action, token, end, index) {
        for (let i = 0; i < index; i += 3)
          if (this.actions[i] == action)
            return index;
        this.actions[index++] = action;
        this.actions[index++] = token;
        this.actions[index++] = end;
        return index;
      }
      addActions(stack, token, end, index) {
        let { state } = stack, { parser: parser2 } = stack.p, { data } = parser2;
        for (let set = 0; set < 2; set++) {
          for (let i = parser2.stateSlot(
            state,
            set ? 2 : 1

          ); ; i += 3) {
            if (data[i] == 65535) {
              if (data[i + 1] == 1) {
                i = pair(data, i + 2);
              } else {
                if (index == 0 && data[i + 1] == 2)
                  index = this.putAction(pair(data, i + 2), token, end, index);
                break;
              }
            }
            if (data[i] == token)
              index = this.putAction(pair(data, i + 1), token, end, index);
          }
        }
        return index;
      }
    };
    var Parse = class {
      constructor(parser2, input, fragments, ranges) {
        this.parser = parser2;
        this.input = input;
        this.ranges = ranges;
        this.recovering = 0;
        this.nextStackID = 9812;
        this.minStackPos = 0;
        this.reused = [];
        this.stoppedAt = null;
        this.lastBigReductionStart = -1;
        this.lastBigReductionSize = 0;
        this.bigReductionCount = 0;
        this.stream = new InputStream(input, ranges);
        this.tokens = new TokenCache(parser2, this.stream);
        this.topTerm = parser2.top[1];
        let { from } = ranges[0];
        this.stacks = [Stack.start(this, parser2.top[0], from)];
        this.fragments = fragments.length && this.stream.end - from > parser2.bufferLength * 4 ? new FragmentCursor(fragments, parser2.nodeSet) : null;
      }
      get parsedPos() {
        return this.minStackPos;
      }

      advance() {
        let stacks = this.stacks, pos = this.minStackPos;
        let newStacks = this.stacks = [];
        let stopped, stoppedTokens;
        if (this.bigReductionCount > 300 && stacks.length == 1) {
          let [s] = stacks;
          while (s.forceReduce() && s.stack.length && s.stack[s.stack.length - 2] >= this.lastBigReductionStart) {
          }
          this.bigReductionCount = this.lastBigReductionSize = 0;
        }
        for (let i = 0; i < stacks.length; i++) {
          let stack = stacks[i];
          for (; ; ) {
            this.tokens.mainToken = null;
            if (stack.pos > pos) {
              newStacks.push(stack);
            } else if (this.advanceStack(stack, newStacks, stacks)) {
              continue;
            } else {
              if (!stopped) {
                stopped = [];
                stoppedTokens = [];
              }
              stopped.push(stack);
              let tok = this.tokens.getMainToken(stack);
              stoppedTokens.push(tok.value, tok.end);
            }
            break;
          }
        }
        if (!newStacks.length) {
          let finished = stopped && findFinished(stopped);
          if (finished) {
            if (verbose)
              console.log("Finish with " + this.stackID(finished));
            return this.stackToTree(finished);
          }
          if (this.parser.strict) {
            if (verbose && stopped)
              console.log("Stuck with token " + (this.tokens.mainToken ? this.parser.getName(this.tokens.mainToken.value) : "none"));
            throw new SyntaxError("No parse at " + pos);
          }
          if (!this.recovering)
            this.recovering = 5;
        }
        if (this.recovering && stopped) {
          let finished = this.stoppedAt != null && stopped[0].pos > this.stoppedAt ? stopped[0] : this.runRecovery(stopped, stoppedTokens, newStacks);
          if (finished) {
            if (verbose)
              console.log("Force-finish " + this.stackID(finished));
            return this.stackToTree(finished.forceAll());
          }
        }
        if (this.recovering) {
          let maxRemaining = this.recovering == 1 ? 1 : this.recovering * 3;
          if (newStacks.length > maxRemaining) {
            newStacks.sort((a, b) => b.score - a.score);
            while (newStacks.length > maxRemaining)
              newStacks.pop();
          }
          if (newStacks.some((s) => s.reducePos > pos))
            this.recovering--;
        } else if (newStacks.length > 1) {
          outer: for (let i = 0; i < newStacks.length - 1; i++) {
            let stack = newStacks[i];
            for (let j = i + 1; j < newStacks.length; j++) {
              let other = newStacks[j];
              if (stack.sameState(other) || stack.buffer.length > 500 && other.buffer.length > 500) {
                if ((stack.score - other.score || stack.buffer.length - other.buffer.length) > 0) {
                  newStacks.splice(j--, 1);
                } else {
                  newStacks.splice(i--, 1);
                  continue outer;
                }
              }
            }
          }
          if (newStacks.length > 12) {
            newStacks.sort((a, b) => b.score - a.score);
            newStacks.splice(
              12,
              newStacks.length - 12

            );
          }
        }
        this.minStackPos = newStacks[0].pos;
        for (let i = 1; i < newStacks.length; i++)
          if (newStacks[i].pos < this.minStackPos)
            this.minStackPos = newStacks[i].pos;
        return null;
      }
      stopAt(pos) {
        if (this.stoppedAt != null && this.stoppedAt < pos)
          throw new RangeError("Can't move stoppedAt forward");
        this.stoppedAt = pos;
      }

      advanceStack(stack, stacks, split) {
        let start = stack.pos, { parser: parser2 } = this;
        let base = verbose ? this.stackID(stack) + " -> " : "";
        if (this.stoppedAt != null && start > this.stoppedAt)
          return stack.forceReduce() ? stack : null;
        if (this.fragments) {
          let strictCx = stack.curContext && stack.curContext.tracker.strict, cxHash = strictCx ? stack.curContext.hash : 0;
          for (let cached = this.fragments.nodeAt(start); cached; ) {
            let match = this.parser.nodeSet.types[cached.type.id] == cached.type ? parser2.getGoto(stack.state, cached.type.id) : -1;
            if (match > -1 && cached.length && (!strictCx || (cached.prop(common.NodeProp.contextHash) || 0) == cxHash)) {
              stack.useNode(cached, match);
              if (verbose)
                console.log(base + this.stackID(stack) + ` (via reuse of ${parser2.getName(cached.type.id)})`);
              return true;
            }
            if (!(cached instanceof common.Tree) || cached.children.length == 0 || cached.positions[0] > 0)
              break;
            let inner = cached.children[0];
            if (inner instanceof common.Tree && cached.positions[0] == 0)
              cached = inner;
            else
              break;
          }
        }
        let defaultReduce = parser2.stateSlot(
          stack.state,
          4

        );
        if (defaultReduce > 0) {
          stack.reduce(defaultReduce);
          if (verbose)
            console.log(base + this.stackID(stack) + ` (via always-reduce ${parser2.getName(
              defaultReduce & 65535
              /* Action.ValueMask */
            )})`);
          return true;
        }
        if (stack.stack.length >= 8400) {
          while (stack.stack.length > 6e3 && stack.forceReduce()) {
          }
        }
        let actions = this.tokens.getActions(stack);
        for (let i = 0; i < actions.length; ) {
          let action = actions[i++], term = actions[i++], end = actions[i++];
          let last = i == actions.length || !split;
          let localStack = last ? stack : stack.split();
          let main = this.tokens.mainToken;
          localStack.apply(action, term, main ? main.start : localStack.pos, end);
          if (verbose)
            console.log(base + this.stackID(localStack) + ` (via ${(action & 65536) == 0 ? "shift" : `reduce of ${parser2.getName(
              action & 65535

            )}`} for ${parser2.getName(term)} @ ${start}${localStack == stack ? "" : ", split"})`);
          if (last)
            return true;
          else if (localStack.pos > start)
            stacks.push(localStack);
          else
            split.push(localStack);
        }
        return false;
      }

      advanceFully(stack, newStacks) {
        let pos = stack.pos;
        for (; ; ) {
          if (!this.advanceStack(stack, null, null))
            return false;
          if (stack.pos > pos) {
            pushStackDedup(stack, newStacks);
            return true;
          }
        }
      }
      runRecovery(stacks, tokens, newStacks) {
        let finished = null, restarted = false;
        for (let i = 0; i < stacks.length; i++) {
          let stack = stacks[i], token = tokens[i << 1], tokenEnd = tokens[(i << 1) + 1];
          let base = verbose ? this.stackID(stack) + " -> " : "";
          if (stack.deadEnd) {
            if (restarted)
              continue;
            restarted = true;
            stack.restart();
            if (verbose)
              console.log(base + this.stackID(stack) + " (restarted)");
            let done = this.advanceFully(stack, newStacks);
            if (done)
              continue;
          }
          let force = stack.split(), forceBase = base;
          for (let j = 0; j < 10 && force.forceReduce(); j++) {
            if (verbose)
              console.log(forceBase + this.stackID(force) + " (via force-reduce)");
            let done = this.advanceFully(force, newStacks);
            if (done)
              break;
            if (verbose)
              forceBase = this.stackID(force) + " -> ";
          }
          for (let insert of stack.recoverByInsert(token)) {
            if (verbose)
              console.log(base + this.stackID(insert) + " (via recover-insert)");
            this.advanceFully(insert, newStacks);
          }
          if (this.stream.end > stack.pos) {
            if (tokenEnd == stack.pos) {
              tokenEnd++;
              token = 0;
            }
            stack.recoverByDelete(token, tokenEnd);
            if (verbose)
              console.log(base + this.stackID(stack) + ` (via recover-delete ${this.parser.getName(token)})`);
            pushStackDedup(stack, newStacks);
          } else if (!finished || finished.score < force.score) {
            finished = force;
          }
        }
        return finished;
      }

      stackToTree(stack) {
        stack.close();
        return common.Tree.build({
          buffer: StackBufferCursor.create(stack),
          nodeSet: this.parser.nodeSet,
          topID: this.topTerm,
          maxBufferLength: this.parser.bufferLength,
          reused: this.reused,
          start: this.ranges[0].from,
          length: stack.pos - this.ranges[0].from,
          minRepeatType: this.parser.minRepeatTerm
        });
      }
      stackID(stack) {
        let id2 = (stackIDs || (stackIDs =  new WeakMap())).get(stack);
        if (!id2)
          stackIDs.set(stack, id2 = String.fromCodePoint(this.nextStackID++));
        return id2 + stack;
      }
    };
    function pushStackDedup(stack, newStacks) {
      for (let i = 0; i < newStacks.length; i++) {
        let other = newStacks[i];
        if (other.pos == stack.pos && other.sameState(stack)) {
          if (newStacks[i].score < stack.score)
            newStacks[i] = stack;
          return;
        }
      }
      newStacks.push(stack);
    }
    var Dialect = class {
      constructor(source, flags, disabled) {
        this.source = source;
        this.flags = flags;
        this.disabled = disabled;
      }
      allows(term) {
        return !this.disabled || this.disabled[term] == 0;
      }
    };
    var id = (x) => x;
    var ContextTracker = class {

      constructor(spec) {
        this.start = spec.start;
        this.shift = spec.shift || id;
        this.reduce = spec.reduce || id;
        this.reuse = spec.reuse || id;
        this.hash = spec.hash || (() => 0);
        this.strict = spec.strict !== false;
      }
    };
    var LRParser = class _LRParser extends common.Parser {

      constructor(spec) {
        super();
        this.wrappers = [];
        if (spec.version != 14)
          throw new RangeError(`Parser version (${spec.version}) doesn't match runtime version (${14})`);
        let nodeNames = spec.nodeNames.split(" ");
        this.minRepeatTerm = nodeNames.length;
        for (let i = 0; i < spec.repeatNodeCount; i++)
          nodeNames.push("");
        let topTerms = Object.keys(spec.topRules).map((r) => spec.topRules[r][1]);
        let nodeProps = [];
        for (let i = 0; i < nodeNames.length; i++)
          nodeProps.push([]);
        function setProp(nodeID, prop, value) {
          nodeProps[nodeID].push([prop, prop.deserialize(String(value))]);
        }
        if (spec.nodeProps)
          for (let propSpec of spec.nodeProps) {
            let prop = propSpec[0];
            if (typeof prop == "string")
              prop = common.NodeProp[prop];
            for (let i = 1; i < propSpec.length; ) {
              let next = propSpec[i++];
              if (next >= 0) {
                setProp(next, prop, propSpec[i++]);
              } else {
                let value = propSpec[i + -next];
                for (let j = -next; j > 0; j--)
                  setProp(propSpec[i++], prop, value);
                i++;
              }
            }
          }
        this.nodeSet = new common.NodeSet(nodeNames.map((name, i) => common.NodeType.define({
          name: i >= this.minRepeatTerm ? void 0 : name,
          id: i,
          props: nodeProps[i],
          top: topTerms.indexOf(i) > -1,
          error: i == 0,
          skipped: spec.skippedNodes && spec.skippedNodes.indexOf(i) > -1
        })));
        if (spec.propSources)
          this.nodeSet = this.nodeSet.extend(...spec.propSources);
        this.strict = false;
        this.bufferLength = common.DefaultBufferLength;
        let tokenArray = decodeArray(spec.tokenData);
        this.context = spec.context;
        this.specializerSpecs = spec.specialized || [];
        this.specialized = new Uint16Array(this.specializerSpecs.length);
        for (let i = 0; i < this.specializerSpecs.length; i++)
          this.specialized[i] = this.specializerSpecs[i].term;
        this.specializers = this.specializerSpecs.map(getSpecializer);
        this.states = decodeArray(spec.states, Uint32Array);
        this.data = decodeArray(spec.stateData);
        this.goto = decodeArray(spec.goto);
        this.maxTerm = spec.maxTerm;
        this.tokenizers = spec.tokenizers.map((value) => typeof value == "number" ? new TokenGroup(tokenArray, value) : value);
        this.topRules = spec.topRules;
        this.dialects = spec.dialects || {};
        this.dynamicPrecedences = spec.dynamicPrecedences || null;
        this.tokenPrecTable = spec.tokenPrec;
        this.termNames = spec.termNames || null;
        this.maxNode = this.nodeSet.types.length - 1;
        this.dialect = this.parseDialect();
        this.top = this.topRules[Object.keys(this.topRules)[0]];
      }
      createParse(input, fragments, ranges) {
        let parse = new Parse(this, input, fragments, ranges);
        for (let w of this.wrappers)
          parse = w(parse, input, fragments, ranges);
        return parse;
      }

      getGoto(state, term, loose = false) {
        let table = this.goto;
        if (term >= table[0])
          return -1;
        for (let pos = table[term + 1]; ; ) {
          let groupTag = table[pos++], last = groupTag & 1;
          let target = table[pos++];
          if (last && loose)
            return target;
          for (let end = pos + (groupTag >> 1); pos < end; pos++)
            if (table[pos] == state)
              return target;
          if (last)
            return -1;
        }
      }

      hasAction(state, terminal) {
        let data = this.data;
        for (let set = 0; set < 2; set++) {
          for (let i = this.stateSlot(
            state,
            set ? 2 : 1

          ), next; ; i += 3) {
            if ((next = data[i]) == 65535) {
              if (data[i + 1] == 1)
                next = data[i = pair(data, i + 2)];
              else if (data[i + 1] == 2)
                return pair(data, i + 2);
              else
                break;
            }
            if (next == terminal || next == 0)
              return pair(data, i + 1);
          }
        }
        return 0;
      }

      stateSlot(state, slot) {
        return this.states[state * 6 + slot];
      }

      stateFlag(state, flag) {
        return (this.stateSlot(
          state,
          0

        ) & flag) > 0;
      }

      validAction(state, action) {
        return !!this.allActions(state, (a) => a == action ? true : null);
      }

      allActions(state, action) {
        let deflt = this.stateSlot(
          state,
          4

        );
        let result = deflt ? action(deflt) : void 0;
        for (let i = this.stateSlot(
          state,
          1

        ); result == null; i += 3) {
          if (this.data[i] == 65535) {
            if (this.data[i + 1] == 1)
              i = pair(this.data, i + 2);
            else
              break;
          }
          result = action(pair(this.data, i + 1));
        }
        return result;
      }

      nextStates(state) {
        let result = [];
        for (let i = this.stateSlot(
          state,
          1

        ); ; i += 3) {
          if (this.data[i] == 65535) {
            if (this.data[i + 1] == 1)
              i = pair(this.data, i + 2);
            else
              break;
          }
          if ((this.data[i + 2] & 65536 >> 16) == 0) {
            let value = this.data[i + 1];
            if (!result.some((v, i2) => i2 & 1 && v == value))
              result.push(this.data[i], value);
          }
        }
        return result;
      }

      configure(config) {
        let copy = Object.assign(Object.create(_LRParser.prototype), this);
        if (config.props)
          copy.nodeSet = this.nodeSet.extend(...config.props);
        if (config.top) {
          let info = this.topRules[config.top];
          if (!info)
            throw new RangeError(`Invalid top rule name ${config.top}`);
          copy.top = info;
        }
        if (config.tokenizers)
          copy.tokenizers = this.tokenizers.map((t) => {
            let found = config.tokenizers.find((r) => r.from == t);
            return found ? found.to : t;
          });
        if (config.specializers) {
          copy.specializers = this.specializers.slice();
          copy.specializerSpecs = this.specializerSpecs.map((s, i) => {
            let found = config.specializers.find((r) => r.from == s.external);
            if (!found)
              return s;
            let spec = Object.assign(Object.assign({}, s), { external: found.to });
            copy.specializers[i] = getSpecializer(spec);
            return spec;
          });
        }
        if (config.contextTracker)
          copy.context = config.contextTracker;
        if (config.dialect)
          copy.dialect = this.parseDialect(config.dialect);
        if (config.strict != null)
          copy.strict = config.strict;
        if (config.wrap)
          copy.wrappers = copy.wrappers.concat(config.wrap);
        if (config.bufferLength != null)
          copy.bufferLength = config.bufferLength;
        return copy;
      }

      hasWrappers() {
        return this.wrappers.length > 0;
      }

      getName(term) {
        return this.termNames ? this.termNames[term] : String(term <= this.maxNode && this.nodeSet.types[term].name || term);
      }

      get eofTerm() {
        return this.maxNode + 1;
      }

      get topNode() {
        return this.nodeSet.types[this.top[1]];
      }

      dynamicPrecedence(term) {
        let prec = this.dynamicPrecedences;
        return prec == null ? 0 : prec[term] || 0;
      }

      parseDialect(dialect) {
        let values = Object.keys(this.dialects), flags = values.map(() => false);
        if (dialect)
          for (let part of dialect.split(" ")) {
            let id2 = values.indexOf(part);
            if (id2 >= 0)
              flags[id2] = true;
          }
        let disabled = null;
        for (let i = 0; i < values.length; i++)
          if (!flags[i]) {
            for (let j = this.dialects[values[i]], id2; (id2 = this.data[j++]) != 65535; )
              (disabled || (disabled = new Uint8Array(this.maxTerm + 1)))[id2] = 1;
          }
        return new Dialect(dialect, flags, disabled);
      }

      static deserialize(spec) {
        return new _LRParser(spec);
      }
    };
    function pair(data, off) {
      return data[off] | data[off + 1] << 16;
    }
    function findFinished(stacks) {
      let best = null;
      for (let stack of stacks) {
        let stopped = stack.p.stoppedAt;
        if ((stack.pos == stack.p.stream.end || stopped != null && stack.pos > stopped) && stack.p.parser.stateFlag(
          stack.state,
          2

        ) && (!best || best.score < stack.score))
          best = stack;
      }
      return best;
    }
    function getSpecializer(spec) {
      if (spec.external) {
        let mask = spec.extend ? 1 : 0;
        return (value, stack) => spec.external(value, stack) << 1 | mask;
      }
      return spec.get;
    }
    exports2.ContextTracker = ContextTracker;
    exports2.ExternalTokenizer = ExternalTokenizer2;
    exports2.InputStream = InputStream;
    exports2.LRParser = LRParser;
    exports2.LocalTokenGroup = LocalTokenGroup;
    exports2.Stack = Stack;
  }
});

var lrMod = require_dist2();
var baseNamemap = {"Prelude":"prelude","Use_stmt":"use-stmt","Import_stmt":"import-stmt","Import_source":"import-source","Import_special":"import-special","Import_name":"import-name","Include_spec":"include-spec","Include_name_spec":"include-name-spec","Include_type_spec":"include-type-spec","Include_data_spec":"include-data-spec","Include_module_spec":"include-module-spec","Provide_stmt":"provide-stmt","Provide_vals_stmt":"provide-vals-stmt","Provide_types_stmt":"provide-types-stmt","Provide_block":"provide-block","Provide_spec":"provide-spec","Name_spec":"name-spec","Data_name_spec":"data-name-spec","Provide_name_spec":"provide-name-spec","Provide_type_spec":"provide-type-spec","Provide_data_spec":"provide-data-spec","Provide_module_spec":"provide-module-spec","Hiding_spec":"hiding-spec","Module_ref":"module-ref","Comma_names":"comma-names","Block":"block","Stmt":"stmt","Spy_stmt":"spy-stmt","Spy_contents":"spy-contents","Spy_field":"spy-field","Type_expr":"type-expr","Newtype_expr":"newtype-expr","Let_expr":"let-expr","Binding":"binding","Tuple_binding":"tuple-binding","Name_binding":"name-binding","Toplevel_binding":"toplevel-binding","Multi_let_expr":"multi-let-expr","Let_binding":"let-binding","Letrec_expr":"letrec-expr","Type_bind":"type-bind","Newtype_bind":"newtype-bind","Type_let_bind":"type-let-bind","Type_let_expr":"type-let-expr","Contract_stmt":"contract-stmt","Fun_expr":"fun-expr","Fun_header":"fun-header","Ty_params":"ty-params","Args":"args","Bad_args":"bad-args","Return_ann":"return-ann","Doc_string":"doc-string","Where_clause":"where-clause","Check_expr":"check-expr","Check_test":"check-test","Data_expr":"data-expr","Variant_constructor":"variant-constructor","First_data_variant":"first-data-variant","Data_variant":"data-variant","Variant_members":"variant-members","Variant_member":"variant-member","Data_with":"data-with","Data_sharing":"data-sharing","Var_expr":"var-expr","Rec_expr":"rec-expr","Assign_expr":"assign-expr","When_expr":"when-expr","Binop_expr":"binop-expr","Binop":"binop","Check_op":"check-op","Check_op_postfix":"check-op-postfix","Expr":"expr","Template_expr":"template-expr","Paren_expr":"paren-expr","Id_expr":"id-expr","Prim_expr":"prim-expr","Num_expr":"num-expr","Frac_expr":"frac-expr","Rfrac_expr":"rfrac-expr","Bool_expr":"bool-expr","String_expr":"string-expr","Lambda_expr":"lambda-expr","Method_expr":"method-expr","App_expr":"app-expr","App_args":"app-args","Opt_comma_binops":"opt-comma-binops","Comma_binops":"comma-binops","Trailing_opt_comma_binops":"trailing-opt-comma-binops","Inst_expr":"inst-expr","Tuple_expr":"tuple-expr","Tuple_fields":"tuple-fields","Tuple_get":"tuple-get","Obj_expr":"obj-expr","Obj_fields":"obj-fields","Obj_field":"obj-field","Fields":"fields","Field":"field","Key":"key","Construct_expr":"construct-expr","Construct_modifier":"construct-modifier","Table_expr":"table-expr","Table_headers":"table-headers","List_table_header":"list-table-header","Table_header":"table-header","Table_rows":"table-rows","Table_row":"table-row","Table_items":"table-items","List_table_item":"list-table-item","Reactor_expr":"reactor-expr","Dot_expr":"dot-expr","Bracket_expr":"bracket-expr","Get_bang_expr":"get-bang-expr","Extend_expr":"extend-expr","Update_expr":"update-expr","If_expr":"if-expr","Else_if":"else-if","If_pipe_expr":"if-pipe-expr","If_pipe_branch":"if-pipe-branch","Cases_binding":"cases-binding","Cases_args":"cases-args","Cases_expr":"cases-expr","Cases_branch":"cases-branch","For_bind":"for-bind","For_expr":"for-expr","Column_order":"column-order","Table_select":"table-select","Table_filter":"table-filter","Table_order":"table-order","Table_extract":"table-extract","Table_update":"table-update","Table_extend":"table-extend","Table_extend_fields":"table-extend-fields","List_table_extend_field":"list-table-extend-field","Table_extend_field":"table-extend-field","Load_table_expr":"load-table-expr","Load_table_specs":"load-table-specs","Load_table_spec":"load-table-spec","User_block_expr":"user-block-expr","Ann":"ann","Name_ann":"name-ann","Comma_ann_field":"comma-ann-field","Trailing_opt_comma_ann_field":"trailing-opt-comma-ann-field","Record_ann":"record-ann","Ann_field":"ann-field","Tuple_ann":"tuple-ann","Noparen_arrow_ann":"noparen-arrow-ann","Arrow_ann_args":"arrow-ann-args","Arrow_ann":"arrow-ann","App_ann":"app-ann","Comma_anns":"comma-anns","Pred_ann":"pred-ann","Dot_ann":"dot-ann"};
var staticNamemap = {"Prelude":"prelude","Use_stmt":"use-stmt","Import_stmt":"import-stmt","Import_source":"import-source","Import_special":"import-special","Import_name":"import-name","Include_spec":"include-spec","Include_name_spec":"include-name-spec","Include_type_spec":"include-type-spec","Include_data_spec":"include-data-spec","Include_module_spec":"include-module-spec","Provide_stmt":"provide-stmt","Provide_vals_stmt":"provide-vals-stmt","Provide_types_stmt":"provide-types-stmt","Provide_block":"provide-block","Provide_spec":"provide-spec","Name_spec":"name-spec","Data_name_spec":"data-name-spec","Provide_name_spec":"provide-name-spec","Provide_type_spec":"provide-type-spec","Provide_data_spec":"provide-data-spec","Provide_module_spec":"provide-module-spec","Hiding_spec":"hiding-spec","Module_ref":"module-ref","Comma_names":"comma-names","Block":"block","Stmt":"stmt","Spy_stmt":"spy-stmt","Spy_contents":"spy-contents","Spy_field":"spy-field","Type_expr":"type-expr","Newtype_expr":"newtype-expr","Let_expr":"let-expr","Binding":"binding","Tuple_binding":"tuple-binding","Name_binding":"name-binding","Toplevel_binding":"toplevel-binding","Multi_let_expr":"multi-let-expr","Let_binding":"let-binding","Letrec_expr":"letrec-expr","Type_bind":"type-bind","Newtype_bind":"newtype-bind","Type_let_bind":"type-let-bind","Type_let_expr":"type-let-expr","Contract_stmt":"contract-stmt","Fun_expr":"fun-expr","Fun_header":"fun-header","Ty_params":"ty-params","Args":"args","Bad_args":"bad-args","Return_ann":"return-ann","Doc_string":"doc-string","Where_clause":"where-clause","Check_expr":"check-expr","Check_test":"check-test","Data_expr":"data-expr","Variant_constructor":"variant-constructor","First_data_variant":"first-data-variant","Data_variant":"data-variant","Variant_members":"variant-members","Variant_member":"variant-member","Data_with":"data-with","Data_sharing":"data-sharing","Var_expr":"var-expr","Rec_expr":"rec-expr","Assign_expr":"assign-expr","When_expr":"when-expr","Binop_expr":"binop-expr","Binop":"binop","Check_op":"check-op","Check_op_postfix":"check-op-postfix","Expr":"expr","Template_expr":"template-expr","Paren_expr":"paren-expr","Id_expr":"id-expr","Prim_expr":"prim-expr","Num_expr":"num-expr","Frac_expr":"frac-expr","Rfrac_expr":"rfrac-expr","Bool_expr":"bool-expr","String_expr":"string-expr","Lambda_expr":"lambda-expr","Method_expr":"method-expr","App_expr":"app-expr","App_args":"app-args","Opt_comma_binops":"opt-comma-binops","Comma_binops":"comma-binops","Trailing_opt_comma_binops":"trailing-opt-comma-binops","Inst_expr":"inst-expr","Tuple_expr":"tuple-expr","Tuple_fields":"tuple-fields","Tuple_get":"tuple-get","Obj_expr":"obj-expr","Obj_fields":"obj-fields","Obj_field":"obj-field","Fields":"fields","Field":"field","Key":"key","Construct_expr":"construct-expr","Construct_modifier":"construct-modifier","Table_expr":"table-expr","Table_headers":"table-headers","List_table_header":"list-table-header","Table_header":"table-header","Table_rows":"table-rows","Table_row":"table-row","Table_items":"table-items","List_table_item":"list-table-item","Reactor_expr":"reactor-expr","Dot_expr":"dot-expr","Bracket_expr":"bracket-expr","Get_bang_expr":"get-bang-expr","Extend_expr":"extend-expr","Update_expr":"update-expr","If_expr":"if-expr","Else_if":"else-if","If_pipe_expr":"if-pipe-expr","If_pipe_branch":"if-pipe-branch","Cases_binding":"cases-binding","Cases_args":"cases-args","Cases_expr":"cases-expr","Cases_branch":"cases-branch","For_bind":"for-bind","For_expr":"for-expr","Column_order":"column-order","Table_select":"table-select","Table_filter":"table-filter","Table_order":"table-order","Table_extract":"table-extract","Table_update":"table-update","Table_extend":"table-extend","Table_extend_fields":"table-extend-fields","List_table_extend_field":"list-table-extend-field","Table_extend_field":"table-extend-field","Load_table_expr":"load-table-expr","Load_table_specs":"load-table-specs","Load_table_spec":"load-table-spec","User_block_expr":"user-block-expr","Ann":"ann","Name_ann":"name-ann","Comma_ann_field":"comma-ann-field","Trailing_opt_comma_ann_field":"trailing-opt-comma-ann-field","Record_ann":"record-ann","Ann_field":"ann-field","Tuple_ann":"tuple-ann","Noparen_arrow_ann":"noparen-arrow-ann","Arrow_ann_args":"arrow-ann-args","Arrow_ann":"arrow-ann","App_ann":"app-ann","Comma_anns":"comma-anns","Pred_ann":"pred-ann","Dot_ann":"dot-ann","Resource_stmt":"resource-stmt","String_ann":"string-ann","Row_tail":"row-tail"};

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

var pyretTokensExt = new lrMod.ExternalTokenizer(function(inp) {
  var p = inp.pos;
  if (p >= curLen) return;
  var sl = curPosToSlot[p];
  if (sl < 0) return;
  var tm = curSlotTerm[sl];
  if (tm >= 0) inp.acceptTokenTo(tm, curSlotEnd[sl]);
});

function fakeRequire(id) {
  if (id === "@lezer/lr") return lrMod;
  if (id === "./tokens") return { pyretTokens: pyretTokensExt };
  throw new Error("Unexpected Lezer dependency: " + id);
}

var staticTermsMod = (function() {
  var module = { exports: {} };
  var exports = module.exports;

module.exports = {
  AND: 1,
  AS: 2,
  ASCENDING: 3,
  ASK: 4,
  BANG: 5,
  BAR: 6,
  BECAUSE: 7,
  BLOCK: 8,
  CARET: 9,
  CASES: 10,
  CHECK: 11,
  CHECKCOLON: 12,
  COLON: 13,
  COLONCOLON: 14,
  COLONEQUALS: 15,
  COMMA: 16,
  DASH: 17,
  DATA: 18,
  DESCENDING: 19,
  DOC: 20,
  DOT: 21,
  DOTDOTDOT: 22,
  ELSE: 23,
  ELSECOLON: 24,
  ELSEIF: 25,
  END: 26,
  EQUALEQUAL: 27,
  EQUALS: 28,
  EQUALTILDE: 29,
  EXAMPLES: 30,
  EXAMPLESCOLON: 31,
  FALSE: 32,
  FOR: 33,
  FROM: 34,
  FUN: 35,
  GEQ: 36,
  GT: 37,
  HIDING: 38,
  IF: 39,
  IMPORT: 40,
  INCLUDE: 41,
  IS: 42,
  ISEQUALEQUAL: 43,
  ISEQUALTILDE: 44,
  ISNOT: 45,
  ISNOTEQUALEQUAL: 46,
  ISNOTEQUALTILDE: 47,
  ISNOTROUGHLY: 48,
  ISNOTSPACESHIP: 49,
  ISROUGHLY: 50,
  ISSPACESHIP: 51,
  LAM: 52,
  LANGLE: 53,
  LAZY: 54,
  LBRACE: 55,
  LBRACK: 56,
  LEQ: 57,
  LET: 58,
  LETREC: 59,
  LOAD_TABLE: 60,
  LT: 61,
  METHOD: 62,
  MODULE: 63,
  NAME: 64,
  NEQ: 65,
  NEWTYPE: 66,
  NUMBER: 67,
  OF: 68,
  OR: 69,
  OTHERWISECOLON: 70,
  PARENAFTERBRACE: 71,
  PARENNOSPACE: 72,
  PARENSPACE: 73,
  PERCENT: 74,
  PLUS: 75,
  PROVIDE: 76,
  PROVIDECOLON: 77,
  PROVIDE_TYPES: 78,
  RAISES: 79,
  RAISESNOT: 80,
  RAISESOTHER: 81,
  RAISESSATISFIES: 82,
  RAISESVIOLATES: 83,
  RANGLE: 84,
  RATIONAL: 85,
  RBRACE: 86,
  RBRACK: 87,
  REACTOR: 88,
  REC: 89,
  REF: 90,
  ROUGHRATIONAL: 91,
  ROW: 92,
  RPAREN: 93,
  SANITIZE: 94,
  SATISFIES: 95,
  SATISFIESNOT: 96,
  SEMI: 97,
  SHADOW: 98,
  SHARING: 99,
  SLASH: 100,
  SOURCECOLON: 101,
  SPACESHIP: 102,
  SPY: 103,
  STAR: 104,
  STRING: 105,
  TABLE: 106,
  TABLE_EXTEND: 107,
  TABLE_EXTRACT: 108,
  TABLE_FILTER: 109,
  TABLE_ORDER: 110,
  TABLE_SELECT: 111,
  TABLE_UPDATE: 112,
  THENCOLON: 113,
  THICKARROW: 114,
  THINARROW: 115,
  TIMES: 116,
  TRUE: 117,
  TYPE: 118,
  TYPE_LET: 119,
  USE: 120,
  USING: 121,
  VAR: 122,
  WHEN: 123,
  WHERE: 124,
  WITH: 125,
  Space: 126,
  Program: 127,
  Prelude: 128,
  Use_stmt: 129,
  Import_source: 130,
  Import_special: 131,
  Import_name: 132,
  Provide_stmt: 133,
  Provide_vals_stmt: 134,
  Stmt: 135,
  Type_expr: 136,
  Ty_params: 137,
  Comma_names: 138,
  Ann: 139,
  Name_ann: 140,
  String_ann: 141,
  Record_ann: 142,
  Trailing_opt_comma_ann_field: 143,
  Ann_field: 144,
  Row_tail: 145,
  Arrow_ann: 146,
  Arrow_ann_args: 147,
  Comma_anns: 148,
  Comma_ann_field: 149,
  App_ann: 150,
  Dot_ann: 151,
  Pred_ann: 152,
  Id_expr: 153,
  Tuple_ann: 154,
  Newtype_expr: 155,
  Spy_stmt: 156,
  Binop_expr: 157,
  Expr: 158,
  Paren_expr: 159,
  Prim_expr: 160,
  Num_expr: 161,
  Frac_expr: 162,
  Rfrac_expr: 163,
  Bool_expr: 164,
  String_expr: 165,
  Lambda_expr: 166,
  Fun_header: 167,
  Args: 168,
  Binding: 169,
  Name_binding: 170,
  Tuple_binding: 171,
  Return_ann: 172,
  Bad_args: 173,
  Doc_string: 174,
  Block: 175,
  Where_clause: 176,
  Method_expr: 177,
  App_expr: 178,
  App_args: 179,
  Opt_comma_binops: 180,
  Comma_binops: 181,
  Obj_expr: 182,
  Obj_fields: 183,
  Obj_field: 184,
  Key: 185,
  Tuple_expr: 186,
  Tuple_fields: 187,
  Tuple_get: 188,
  Dot_expr: 189,
  Template_expr: 190,
  Bracket_expr: 191,
  Get_bang_expr: 192,
  Update_expr: 193,
  Fields: 194,
  Field: 195,
  Extend_expr: 196,
  If_expr: 197,
  Else_if: 198,
  If_pipe_expr: 199,
  If_pipe_branch: 200,
  Cases_expr: 201,
  Cases_branch: 202,
  Cases_args: 203,
  Cases_binding: 204,
  For_expr: 205,
  For_bind: 206,
  User_block_expr: 207,
  Inst_expr: 208,
  Multi_let_expr: 209,
  Let_binding: 210,
  Let_expr: 211,
  Toplevel_binding: 212,
  Var_expr: 213,
  Letrec_expr: 214,
  Type_let_expr: 215,
  Type_let_bind: 216,
  Type_bind: 217,
  Newtype_bind: 218,
  Construct_expr: 219,
  Construct_modifier: 220,
  Trailing_opt_comma_binops: 221,
  Table_select: 222,
  Table_extend: 223,
  Table_extend_fields: 224,
  List_table_extend_field: 225,
  Table_extend_field: 226,
  Table_filter: 227,
  Table_order: 228,
  Column_order: 229,
  Table_extract: 230,
  Table_update: 231,
  Table_expr: 232,
  Table_headers: 233,
  List_table_header: 234,
  Table_header: 235,
  Table_rows: 236,
  Table_row: 237,
  Table_items: 238,
  List_table_item: 239,
  Load_table_expr: 240,
  Load_table_specs: 241,
  Load_table_spec: 242,
  Reactor_expr: 243,
  Binop: 244,
  Spy_contents: 245,
  Spy_field: 246,
  Fun_expr: 247,
  Data_expr: 248,
  First_data_variant: 249,
  Variant_constructor: 250,
  Variant_members: 251,
  Variant_member: 252,
  Data_with: 253,
  Data_variant: 254,
  Data_sharing: 255,
  When_expr: 256,
  Rec_expr: 257,
  Assign_expr: 258,
  Check_test: 259,
  Check_op: 260,
  Check_op_postfix: 261,
  Check_expr: 262,
  Contract_stmt: 263,
  Noparen_arrow_ann: 264,
  Provide_types_stmt: 265,
  Provide_block: 266,
  Provide_spec: 267,
  Provide_name_spec: 268,
  Name_spec: 269,
  Hiding_spec: 270,
  Module_ref: 271,
  Provide_type_spec: 272,
  Provide_data_spec: 273,
  Data_name_spec: 274,
  Provide_module_spec: 275,
  Import_stmt: 276,
  Include_spec: 277,
  Include_name_spec: 278,
  Include_type_spec: 279,
  Include_data_spec: 280,
  Include_module_spec: 281,
  Resource_stmt: 282
}
  return module.exports;
})();

var staticParserMod = (function(require) {
  var module = { exports: {} };
  var exports = module.exports;

const {LRParser} = require("@lezer/lr")
const {pyretTokens} = require("./tokens")
exports.parser = LRParser.deserialize({
  version: 14,
  states: "#:[OkQROOO$oQQO'#FRO'gQQO'#FWO'}QQO'#IPO(nQQO'#IQOOQQ'#FV'#FVO(uQQO'#IbO(zQQO'#I[O)SQQO'#I[OOQQ'#I['#I[OOQQ'#Id'#IdO)XQRO'#FQO)XQRO'#FQO/UQROOO(}QQO,5;mO2OQQO'#FkO2VQQO'#FYO2[QQO'#FmO2aQQO'#FqOOQQ'#Fs'#FsOOQQ'#Ft'#FtOOQQ'#Fu'#FuOOQQ'#Fv'#FvOOQQ'#Fw'#FwOOQQ'#Fr'#FrO4dQQO'#F|O6{QQO'#GYOOQQ'#F{'#F{O7YQQO'#FxO7YQQO'#GTO:gQQO'#FoOOQQ'#Gb'#GbO2aQQO'#GiO;TQQO'#GkO;]QQO'#GmO2aQQO'#GqO;eQQO'#GsOOQQ'#Gx'#GxO;uQQO'#GwO;zQQO'#GyO<VQQO'#GuO;zQQO'#GzO<eQQO'#G{O<mQQO'#HPO>sQQO'#HSO2aQQO'#HTO2aQQO'#HXO2aQQO'#HYO>{QQO'#H[O2aQQO'#H]O?TQQO'#H^O?cQQO'#HfO?hQQO'#HiOOQQ'#Fp'#FpO?mQQO'#FnO?tQQO'#HmO?yQQO'#HnO2aQQO'#HvO;zQQO'#HwO@OQQO'#HyOAYQQO'#H|O;eQQO'#H|OOQQ'#FX'#FXOA_QQO,5;rOOQQ,5;r,5;rOAdQQO,5>lOAiQQO'#F`OOQQ,5>k,5>kOAzQQO'#IVOB`QQO'#IVOBeQQO'#ITOBpQQO'#ITOOQQ'#IS'#ISOB{QQO'#IWOCWQQO'#IXOB{QQO'#IZOOQQ'#IR'#IROOQQ,5>l,5>lOCcQQO,5>lOCkQQO,5>|OCpQRO'#FUOOQQ'#FS'#FSOOQQ,5>v,5>vOAdQQO,5>vOGRQQO'#FUOGaQQO,5>vOGfQQO,5>vOOQQ-E<b-E<bOGkQRO,5;lO! {QRO'#FkOOQQ'#Ik'#IkO!!YQRO'#GRO!'vQRO'#FoO!,OQRO'#HyQOQQOOOOQQ1G1X1G1XO!,VQQO,5<hO2aQQO,5>dO!,yQQO,5;tO!-UQQO,5<XOOQQ'#Fk'#FkO!-ZQQO,5<]O!-`QQO'#GYO!-jQQO,5<hO!.UQQO'#FZO!/wQQO'#FkO!0UQQO,5<iO;zQQO,5<iO!0^QQO'#FyO!0iQQO,5<dO!0qQQO'#GTO!0xQQO'#G[O!0}QQO'#G[O!1SQQO'#GZO!1_QQO,5<tOOQQ,5<t,5<tO!1dQQO'#G_O!1lQQO,5<xO!1qQQO,5<dO!1yQQO,5<oO!2RQQO'#GVOOQQ,5<p,5<pO!2YQQO,5<pO!2aQQO,5<{O2aQQO,5<}O!2iQQO,5=OO!2qQQO,5=`OOQQ'#Hj'#HjO2aQQO'#JPO!5oQQO,5<ZO!6]QQO,5=TO!6eQQO,5=VO!2qQQO,5=XO!7OQQO,5=]O!7VQQO'#GRO!7vQQO,5=_O2aQQO,5=cO!7{QQO'#F|O;zQQO'#F}O!8gQQO,5=eOOQQ'#Gv'#GvO!8lQQO,5=aO!8wQQO,5=fO!,yQQO'#G}O!9SQQO'#HOOOQQ'#G|'#G|O!9XQQO,5=gOOQQ'#HQ'#HQO2aQQO,5=kO!9dQQO,5=nO!9lQQO,5=oO!9yQQO,5=sO!:WQQO,5=tO!:bQQO,5=vO!:gQQO,5=wO!:tQQO'#HaO!;YQQO'#H_OOQQ'#I{'#I{O!;kQQO'#H_O!;sQQO,5=xO!;{QQO,5>QO!<^QQO,5>TO!<fQQO,5<YO!<nQQO,5<YO7YQQO,5>XO!<sQQO,5>YO!=OQQO,5>bO!=WQQO,5>cOOQQ'#Hz'#HzOOQQ'#H{'#H{O!=]QQO,5>eO!=dQQO,5>eO!=lQQO,5>hO!=qQQO,5>hOOQQ1G1^1G1^O!=vQQO1G4WO!={QQO'#FbO!>QQQO'#FbO!>VQQO'#FaO!>bQQO,5;zOOQQ,5?p,5?pO!>jQQO,5>qOOQQ-E=S-E=SO!?OQQO'#IUOOQQ,5>o,5>oO!?WQQO,5>oOOQQ,5>r,5>rOOQQ'#IY'#IYO!?]QQO,5>sOOQQ,5>u,5>uO!?hQQO1G4WO!?oQQO1G4WOOQQ1G4W1G4WO2aQQO1G4hO!?wQQO,5;oO!?|QQO1G4bO!@RQQO'#IeO!@WQQO,5;vO!@fQQO1G4bO(}QQO1G4bOOQQ-E<i-E<iO!EnQRO,5<ZO!HqQRO,5>eO!LWQQO'#F^OOQQ'#F_'#F_O!M^QQO'#F`O!NaQQO'#FdO##pQQO'#F]O#$vQQO1G2SOOQQ'#F]'#F]O#%bQQO1G4TOOQQ1G4O1G4OO#%iQQO1G1`O#%nQQO1G1sOOQQ1G1w1G1wO!.ZQQO'#FkO!2qQQO1G2SO#%sQQO'#F[O#&OQQO,5;uO!2qQQO,5<hO#&WQQO1G2TO#&fQQO1G2TO#'QQQO1G2TOOQQ-E<g-E<gO#'YQQO'#FzO#'hQQO'#GPO#'vQQO,5<eO#+TQQO1G2OOOQQ'#G]'#G]O7YQQO,5<vO2aQQO,5<vO#+[QQO,5<vO#+dQQO,5<uO#+uQQO,5<uOOQQ1G2`1G2`O#,QQQO,5<yO#,XQQO,5<yOOQQ1G2d1G2dO#,aQQO1G2OO#,aQQO1G2ZO#,hQQO'#GXOOQQ'#GW'#GWO#,pQQO,5<qOOQQ1G2[1G2[O#,uQQO1G2[O#,zQQO1G2fOOQQ1G2g1G2gO#-VQQO1G2iOOQQ1G2j1G2jO!<^QQO1G2kO#-[QQO1G2zO#-jQQO,5?kOOQQ-E<}-E<}O#0qQQO1G2oO#1XQQO1G2qOOQQ'#Iq'#IqO#1`QQO1G2qOOQQ1G2q1G2qO#1hQQO1G2sO#3sQQO1G2wOOQQ1G2y1G2yOOQQ1G2}1G2}O2aQQO1G3PO<VQQO'#IuO#3}QQO1G2{O;eQQO1G2{O;zQQO'#IvO#4YQQO1G3QO;eQQO1G3QO#4eQQO,5=iO#4jQQO,5=jO<eQQO'#IwO#4oQQO1G3RO;eQQO1G3RO#4zQQO1G3VO#5PQQO'#IxO#5XQQO1G3YO2aQQO1G3YO#5aQQO1G3ZO;zQQO1G3ZO2aQQO1G3_O;zQQO1G3_O#5iQQO1G3`O2aQQO1G3bO#5qQQO1G3cO;zQQO1G3cO!2qQQO,5={OOQQ,5=z,5=zO#5|QQO,5=yOOQQ-E<y-E<yO#6_QQO'#HcO#6iQQO'#I|O#6qQQO'#HbO#6vQQO1G3dO#6{QQO1G3lO#7WQQO'#GgO!0}QQO'#GgO#7]QQO'#GfO#7qQQO1G3oO#7vQQO'#FkOOQQ'#Hl'#HlO#8RQQO'#HkOOQQ1G1t1G1tO#8ZQQO1G1tO#8`QQO1G1tO#8hQQO1G3sO#8pQQO1G3tO;eQQO1G3|O2aQQO1G3}O#8uQQO1G4PO#8}QQO1G4PO2aQQO1G4PO;eQQO1G4SOOQQ1G4S1G4SO#9VQQO7+)rO!2qQQO,5;|O#9^QQO,5;|O#9cQQO,5;{O#9tQQO,5;{O#:PQQO'#FcOOQQ1G1f1G1fO#:WQQO1G1fP#:]QQO'#JUO#:bQQO,5>pOOQQ1G4Z1G4ZOOQQ1G4_1G4_OOQQ,5?q,5?qOOQQ7+)r7+)rO#9VQQO7+)rOOQQ-E=T-E=TO#:jQQO7+*SO#:rQQO1G1ZO#;`QQO7+)|OOQQ,5?P,5?POOQQ-E<c-E<cOOQQ7+)|7+)|O#;gQRO,5?kO#CnQRO1G4PO#CxQQO,5<TO#D`QQO'#F^O#DmQQO'#F_O#ERQQO,5<WO#E^QQO'#FfOOQQ'#Fe'#FeO#EoQQO'#FeO!2qQQO,5<OO#FZQQO,5<OO!2qQQO,5<SO#F`QQO,5<UO#ImQQO7+)oO!2qQQO'#IOO#JTQQO'#IOOOQQ7+)o7+)oO!2qQQO7+&zOOQQ7+'_7+'_O#JYQQO7+'nOOQQ1G1a1G1aO#JtQQO7+'oO;}QQO7+'oO#K`QQO7+'oP#KnQQO'#IiOOQQ,5<f,5<fO#KsQQO,5<fOOQQ,5<k,5<kO#K{QQO,5<kO!2qQQO'#GOOOQQ1G2P1G2PO#LTQQO'#GQO#LYQQO7+'jO#LmQQO1G2bOOQQ1G2b1G2bO2aQQO1G2bO!2qQQO1G2bO!0}QQO'#G[OOQQ,5?X,5?XO#LuQQO1G2aOOQQ-E<k-E<kOOQQ,5?Y,5?YO#MWQQO1G2eOOQQ-E<l-E<lO#M_QQO7+'jO#M_QQO7+'uO2aQQO'#IlO#MrQQO,5<sOOQQ1G2]1G2]O2aQQO7+'vO#MzQQO7+(QO#NPQQO7+(YOOQQ7+(T7+(TO#NUQQO7+(VO!2qQQO'#IgO#NZQQO7+(fOOQQ7+(f7+(fO#NfQQO7+(ZO#NqQQO,5=WO;eQQO7+(]O#NvQQO7+(]OOQQ-E<o-E<oOOQQ7+(]7+(]O2aQQO7+(_O$!bQQO'#FkO$!rQQO'#GrO#'vQQO7+(cO$!wQQO7+(cOOQQ7+(k7+(kOOQQ,5?a,5?aOOQQ-E<s-E<sO;eQQO7+(gO$#PQQO7+(gOOQQ,5?b,5?bOOQQ-E<t-E<tO;eQQO7+(lO$#UQQO7+(lO!2qQQO1G3TO$#ZQQO1G3UOOQQ,5?c,5?cOOQQ-E<u-E<uO;eQQO7+(mO$#`QQO7+(mO$#eQQO7+(qOOQQ,5?d,5?dOOQQ-E<v-E<vO2aQQO7+(tO$#lQQO7+(tO$#vQQO'#HWO$$OQQO'#HUOOQQ'#Iy'#IyO#5aQQO'#HUO$$WQQO7+(uO$$]QQO7+(uO$$eQQO7+(yO$$jQQO7+(yO$$rQQO'#HZO$$zQQO7+(zO$%SQQO7+(|O$%^QQO7+(}O$%cQQO7+(}O$%kQQO1G3gP$&PQQO'#H`O$&UQQO'#HdOOQQ'#I}'#I}O2aQQO'#HdOOQQ,5=},5=}O$&aQQO,5=|OOQQ-E<z-E<zOOQQ7+)O7+)OO2aQQO'#HhO$&iQQO'#HhO$&qQQO'#JOO#7OQQO'#HgOOQQ7+)W7+)WO$&|QQO7+)WO2aQQO,5=RO7YQQO,5=RO$'dQQO,5=QO$'nQQO,5=QOOQQ7+)Z7+)ZO2aQQO,5>WO!<iQQO'#JQO$'uQQO,5>VOOQQ7+'`7+'`O$'}QQO7+'`O#,aQQO7+)_O$(SQQO7+)`O$(eQQO7+)hOOQQ7+)i7+)iO2aQQO7+)kO2aQQO7+)kOOQQ7+)k7+)kO$(jQQO7+)nOOQQ<<M^<<M^O$(oQQO<<M^O$(wQQO1G1hO$)YQQO1G1hOOQQ,5?Q,5?QO$)_QQO1G1gOOQQ-E<d-E<dO$)pQQO,5;}O$)wQQO,5;}OOQQ7+'Q7+'QO$*PQQO1G4[O$*XQQO1G4[OOQQ1G4[1G4[P(YQQO'#JVO$*^QQO<<MnO$*fQQO<<MnO$*kQQO'#IcO$*pQQO7+&uOOQQ7+&u7+&uOOQQ'#I^'#I^OB{QQO'#I_OCWQQO'#I`OB{QQO'#IaOOQQ'#I]'#I]OOQQ<<Mh<<MhO$*xQQO<<MhO$+QQRO'#F^O$+XQRO7+)oO$+`QRO'#F]OOQQ1G1o1G1oO$+gQQO1G1rO$+nQQO1G1rOOQQ1G1r1G1rO$+vQQO,5<QO$,UQQO'#FgO$,^QQO,5<PO$,cQQO1G1jO!2qQQO1G1jO$,kQQO1G1nO$,sQQO1G1pO$/wQQO,5>jO!2qQQO,5>jO$3^QQO<<JfO;}QQO<<KZOOQQ<<KZ<<KZO$3tQQO<<KZPOQQ,5?T,5?TO;zQQO'#IjO$4`QQO1G2QOOQQ1G2Q1G2QO$4hQQO1G2VOOQQ1G2V1G2VO$4pQQO,5<jOOQQ,5<l,5<lO$4{QQO<<KUO#,aQQO7+'|OOQQ7+'|7+'|O$5TQQO7+'|P#5qQQO'#ImP2aQQO'#InO$5]QQO<<KUO$5]QQO<<KaOOQQ,5?W,5?WOOQQ-E<j-E<jO$5eQQO<<KbOOQQ<<Kl<<KlOOQQ<<Kt<<KtOOQQ<<Kq<<KqO$5mQQO,5?ROOQQ-E<e-E<eOOQQ<<LQ<<LQO2aQQO'#GjOOQQ'#Ip'#IpO$6OQQO<<KuOOQQ<<Ku<<KuO;eQQO<<KuO$6ZQQO1G2rO$6nQQO<<KwO;eQQO<<KwP2aQQO'#GlO$6sQQO<<KyO2aQQO,5=^O$6{QQO<<K}O;zQQO'#ItO$7TQQO<<K}O#'vQQO<<K}O$7]QQO<<LROOQQ<<LR<<LRO$7bQQO<<LWOOQQ<<LW<<LWO$7gQQO7+(oOOQQ7+(p7+(pO$7uQQO<<LXOOQQ<<LX<<LXO$7zQQO'#HRO$8SQQO<<L]O$8XQQO<<L`OOQQ<<L`<<L`O2aQQO,5=rO!2qQQO,5=rO$8cQQO,5=qO$8nQQO,5=pOOQQ-E<w-E<wOOQQ<<La<<LaO$8vQQO<<LaO#5aQQO<<LaOOQQ<<Le<<LeO$9OQQO<<LeO2aQQO<<LeOOQQ,5=u,5=uO#5iQQO'#IzO$9WQQO<<LfOOQQ<<Lf<<LfOOQQ<<Lh<<LhOOQQ<<Li<<LiO$9`QQO<<LiO#5qQQO<<LiOOQQ,5>P,5>PO$9hQQO,5>OOOQQ-E<{-E<{POQQ'#I|'#I|O$9sQQO,5>SO$:TQQO,5>SO$:YQQO,5>ROOQQ-E<|-E<|OOQQ<<Lr<<LrOOQQ1G2m1G2mO$:eQQO1G2mOOQQ,5?Z,5?ZO$:mQQO1G2lOOQQ-E<m-E<mOOQQ1G3r1G3rOOQQ,5?l,5?lOOQQ-E=O-E=OOOQQ<<Jz<<JzO#M_QQO<<LyO$;UQQO'#HpO$;XQQO'#HoO$;jQQO'#HtOOQQ'#JS'#JSO$;oQQO<<LzO!<^QQO'#HuO$5]QQO<<LzO$;oQQO<<LzOOQQ<<MS<<MSOOQQ<<MV<<MVO$;}QQO<<MVOOQQ<<MY<<MYO$<SQQOANBxO$<ZQQOANBxOOQQANBxANBxO!2qQQO7+'SO$<cQQO'#IfO$<nQQO1G1iOOQQ,5?o,5?oOOQQ7+)v7+)vO$<vQQO7+)vOOQQ-E=R-E=RO$=OQQOANCYO$=TQQOANCYOOQQ,5>},5>}OOQQ-E<a-E<aOOQQ<<Ja<<JaOOQQ,5>y,5>yO$=YQQO,5>zOOQQ,5>{,5>{O$=eQQOANCSO$=lQQOANCSOOQQANCSANCSO$=tQRO,5>jO$={QRO<<JfO$>SQQO,5?SOOQQ7+'^7+'^O$>_QQO7+'^OOQQ-E<f-E<fO$>fQQO,5<ROOQQ1G1k1G1kOOQQ7+'U7+'UO$>nQQO7+'UOOQQ7+'Y7+'YO$>vQQO7+'[O$AzQQO1G4UOOQQAN@uAN@uO;}QQOAN@uOOQQ,5?U,5?UOOQQ-E<h-E<hOOQQ7+'l7+'lOOQQ7+'q7+'qO$BbQQO'#GSO$BuQQOAN@pO#M_QQO<<KhO2aQQO<<KhO$BzQQOAN@pO$CPQQOAN@{O$CUQQOAN@|OOQQAN@|AN@|O$C^QQO,5=UOOQQ-E<n-E<nOOQQANAaANAaO;eQQOANAaO$CcQQOANAaOOQQ7+(^7+(^OOQQANAcANAcO$ChQQOANAcO$CmQQOANAeOOQQ1G2x1G2xO;eQQOANAiOOQQ,5?`,5?`OOQQ-E<r-E<rO#'vQQOANAiO$CuQQOANAiOOQQANAmANAmOOQQANArANArOOQQANAsANAsO$C}QQO,5=mO$DUQQO,5=mOOQQANAwANAwOOQQANAzANAzO$D^QQO1G3^OOQQ1G3^1G3^O$EmQQO1G3^O$EuQQO1G3[P$FQQQO'#HVO#5aQQOANA{O$FVQQOANA{O2aQQOANBPO$F[QQOANBPOOQQ,5?f,5?fOOQQ-E<x-E<xOOQQANBQANBQO#5qQQOANBTO$FaQQOANBTP$FfQQO'#HeO2aQQO1G3nPOQQ'#JO'#JOO#,aQQO7+(XP!<^QQO'#IoO$5]QQOANBeO$FkQQO'#HqOOQQ,5>[,5>[O!<^QQO'#HsOOQQ,5>Z,5>ZO$;UQQO,5>`O$;XQQO,5>`OOQQ-E=Q-E=QO$5]QQOANBfOOQQ,5>a,5>aO$F|QQOANBfO$;oQQOANBfO2aQQOANBqOOQQG28dG28dO$GRQQOG28dO$GYQQO<<JnOOQQ<<Mb<<MbP$GkQQO'#JTO$GpQQOG28tOOQQG28tG28tOOQQ1G4f1G4fOOQQ,5?r,5?rOOQQG28nG28nO$GuQQOG28nOOQQ-E=U-E=UO$G|QRO1G4UOOQQ<<Jx<<JxP!2qQQO'#IhOOQQ<<Jp<<JpOOQQ<<Jv<<JvOOQQG26aG26aOOQQ,5<n,5<nOOQQG26[G26[O$5]QQOANASOOQQANASANASOOQQG26gG26gOOQQG26hG26hO#0qQQO1G2pO$HTQQOG26{OOQQG26{G26{OOQQG26}G26}O$HYQQOG27POOQQ'#Ir'#IrO$HbQQOG27POOQQG27PG27PO$HjQQOG27TO$HoQQOG27TO;eQQOG27TO$HwQQO1G3XO$IOQQO7+(xO2aQQO7+(xPOQQ,5=q,5=qO$IWQQOG27gOOQQG27gG27gO$I]QQOG27kOOQQG27kG27kO$IbQQOG27oOOQQG27oG27oO$IgQQO7+)YO#M_QQO<<KsO$IwQQOG28POOQQ'#Hr'#HrO;zQQO'#HrOOQQ,5>],5>]O$I|QQO,5>]OOQQ,5>_,5>_OOQQ1G3z1G3zO$JUQQOG28QOOQQG28QG28QO$5]QQOG28QO$JZQQOG28]OOQQLD.OLD.OOOQQLD.`LD.`OOQQLD.YLD.YP#:zQQO'#JWO$M_QROG28]O$MiQQOG26nOOQQ7+([7+([OOQQLD,gLD,gO$MnQQO,5=YO$MvQQOLD,kO$M{QQOLD,kOOQQ-E<p-E<pOOQQLD,kLD,kOOQQLD,oLD,oO;eQQOLD,oO$NTQQOLD,oOOQQ<<Ld<<LdO$NYQQO<<LdOOQQLD-RLD-ROOQQLD-VLD-VOOQQLD-ZLD-ZO$5]QQOANA_OOQQLD-kLD-kOOQQ,5>^,5>^O% iQQO'#JRO% wQQO1G3wOOQQ1G3w1G3wOOQQLD-lLD-lO%!PQQOLD-lO2aQQOLD-wOOQQLD,YLD,YO%!UQQO'#GoO$6ZQQO1G2tO%!gQQO1G2tO;eQQO!$(!VO%!lQQO!$(!VP$H]QQO'#GnO%!qQQO!$(!ZOOQQ!$(!Z!$(!ZO%!vQQOANBOO%#OQQOG26yOOQQ,5?m,5?mOOQQ-E=P-E=POOQQ7+)c7+)cOOQQ!$(#W!$(#WOOQQ!$(#c!$(#cOOQQ'#Gp'#GpO;zQQO'#GpOOQQ,5=Z,5=ZO%#TQQO,5=ZOOQQ7+(`7+(`O$6ZQQO7+(`O%#]QQO!)9EqO;eQQO!)9EqOOQQ!)9Eu!)9EuOOQQG27jG27jOOQQLD,eLD,eOOQQ,5=[,5=[O%#bQQO'#IsO%#pQQO1G2uOOQQ1G2u1G2uOOQQ<<Kz<<KzOOQQ!.K;]!.K;]O%#xQQO!.K;]OOQQ,5?_,5?_OOQQ-E<q-E<qOOQQ7+(a7+(aOOQQ!4/0w!4/0wO%#}QQO'#FoO2aQQO,5>dO2aQQO,5>dO2aQQO'#JPO2aQQO,5=cO2aQQO,5=cO%$eQQO,5>eO%$lQQO,5>eO%$sQQO1G4TO%%[QQO,5?kO2aQQO1G3PO2aQQO1G3PO2aQQO1G3}O2aQQO1G3}O2aQQO1G4PO2aQQO1G4PO%*vQQO'#IOO%*vQQO7+&zO2aQQO7+)kO2aQQO7+)kO%*vQQO,5>jO2aQQOANBqO2aQQOANBqO2aQQOLD-wO2aQQOLD-wO%+[QQO'#FkO%+xQQO'#GwO%+}QQO'#GwO%,SQQO'#HyO%,jQQO,5<hO2aQQO'#JPO%-ZQQO,5<ZO%-qQQO,5=eO%-vQQO,5=eO%-{QQO,5>cO%.QQQO,5>cO%.VQQO,5>eO%.pQQO1G1`O%.uQQO1G4PO%/`QQO'#IOO%/eQQO<<MVO%/jQQO<<MVO%/oQQOG28]O;zQQO'#GyO;zQQO'#GyO;zQQO'#HwO;zQQO'#HwO!,yQQO,5;tO2aQQO7+)kO2aQQO7+)kO%0YQQO'#FYO%0_QQO1G4PO%0gQQO1G4P",
  stateData: "%0o~O#rOS~OxWOyVO!bUO!nQO!oSO!pRO~O#lPOS#tPW#tPY#tPZ#tP[#tPb#tPf#tPn#tPo#tPp#tPq#tPs#tPw#tP!U#tP!X#tP!Y#tP![#tP!]#tP!^#tP!`#tP!b#tP!d#tP!e#tP!i#tP!k#tP!w#tP!z#tP!{#tP!}#tP#U#tP#Z#tP#]#tP#^#tP#_#tP#`#tP#a#tP#b#tP#c#tP#d#tP#i#tP#j#tP#k#tP#n#tP#o#tP'{#tP~PVO!b^O~OSqOWtOYrOZ!^O[!_Ob!YOfoOn!^Oo!_OpfOqsOs!XOwpO!UlO!XjO!Y{O![xO!]yO!^!TO!`mO!daO!ecO!ibO!kbO!wdO!z!UO!}eO#UiO#Z!WO#]gO#^!SO#_}O#`!QO#a!OO#b!PO#c|O#d!RO#ifO#j`O#kzO#o!ZO~Or!cO!b_O!{![O#[!bO#h!bO#nwO~P$tO!X!dO#[!eO#h!eO~Ob!lO!a!mO!b!fO#[!hO#h!hO#j!kO~Oj!oO~P(YO!b!qO~Or!uO!b!rO~O!b!vO~OS#tXW#tXY#tXZ#tX[#tXb#tXf#tXn#tXo#tXp#tXq#tXs#tXw#tX!U#tX!X#tX!Y#tX![#tX!]#tX!^#tX!`#tX!b#tX!d#tX!e#tX!i#tX!k#tX!w#tX!z#tX!{#tX!}#tX#U#tX#Z#tX#]#tX#^#tX#_#tX#`#tX#a#tX#b#tX#c#tX#d#tX#i#tX#j#tX#k#tX#n#tX#o#tX'{#tX~PVOSqOWtOYrOZ!^O[!_Ob!YOfoOn!^Oo!_OpfOqsOs!XOwpO!UlO!XjO!Y{O![xO!]yO!^!TO!`mO!b!{O!daO!ecO!ibO!kbO!wdO!z!UO!{4aO!}eO#UiO#Z!WO#]gO#^!SO#_}O#`!QO#a!OO#b!PO#c|O#d!RO#ifO#j4fO#kzO#n4_O#o!ZO~O'{$uP~P,YO^#SOP$_XT$_XX$_Xa$_Xe$_Xj$_Xk$_Xl$pXm$_Xt$_Xu$_Xz$_X{$_X|$_X}$_X!O$_X!P$_X!Q$_X!R$_X!S$_X!T$_X!V$_X!Y$_X!Z$_X!_$_X!c$_X!g$_X!j$_X!k$_X!m$_X!q$_X!r$_X!s$_X!t$_X!u$_X#R$_X#S$_X#W$_X#Y$_X#h$_X~O_#TO~P/]O!b#UO~O!b#VO~OSqOWtOYrOfoOpfOqsOwpO!UlO!X#YO!Y{O![xO!]yO!^!TO!`mO!b#WO!ecO!ibO!kbO!wdO!z!UO!}eO#]gO#^!SO#_}O#`!QO#a!OO#b!PO#c|O#d!RO#ifO#kzO~O!b#ZO~OSqOWtOYrOfoOpfOqsOwpO!UlO!V#[O!Y{O![xO!]yO!^!TO!_#[O!`#bO!ecO!ibO!kbO!wdO!x#gO!z!UO!|#dO!}eO#]gO#^!SO#_}O#`!QO#a!OO#b!PO#c|O#d!RO#ifO#kzO!i#}P!j#}P!k#}P~O!XjO!b#]O#UiO~P4iO!V#[O!_#[O!i#}P!j#}P!k#}P~OP#sOT#qOX#sOa#sOe#oOk#sOm#sOt#sOu#sO!V#rO!Y#pO!Z#sO!_#sO!c#sO!g#sO!j#lO!k#nO!m#sO#W#sO#Y#sO#h#sOj$cXz$cX{$cX|$cX}$cX!O$cX!P$cX!Q$cX!R$cX!S$cX!T$cX!q$cX!r$cX!s$cX!t$cX!u$cX#R$cX#S$cX!x$cXW$cXV$cX#p$cXU$cX~O#P$cX#T$cX]$cX`$cX!y$cX#e$cX#O$cX#V$cX~P7kOW#wO]#wO~O!j#xO!k#xO~O!b3{O!{4bO#n4`Oj$uP~P$tOl#|O~O!X$OO!b#}O#UiO~O!X$OO!b#}O#UiO#nwO~O!b$TO!d$UO~O!W$XOS%tPW%tPY%tPf%tPp%tPq%tPw%tP!U%tP!X%tP!Y%tP![%tP!]%tP!^%tP!`%tP!b%tP!e%tP!i%tP!k%tP!w%tP!z%tP!}%tP#]%tP#^%tP#_%tP#`%tP#a%tP#b%tP#c%tP#d%tP#i%tP#k%tP~O!b$ZO#]$ZO~O!b$_O#]$_O~O!b$aO#]$aOj&RP#O&RP~O]$fO~O]$gO~O]$hO~P2aO!b$jO~O!b$kO~Oz$nO{$nO|$nO}$nO!O$nO!P$nO!Q$nO!R$nO!S$nO!T$nO!q$nO!r$oO!s$nO!t$nO!u$nO#R$nO#S$nOj&mX~O#]$rO~Oj$tO~O!b!fO~O!Y$wO!b$vO#]$vOU$TP!x$TP~Oe$zOQ&yX`&yXj&yX]&yXv&yX~O!b${O~Ov$}O`&wXj&wX~OQ%PO`&wXj&wX~O!b!fO#[!hO#h!hO~O!b!fO#[%RO#h%RO~O`%UOj%WO~O!j%XO~O!j%YOS#xXW#xXY#xXZ#xX[#xXb#xXf#xXn#xXo#xXp#xXq#xXs#xXw#xXx#xXy#xX!U#xX!X#xX!Y#xX![#xX!]#xX!^#xX!`#xX!b#xX!d#xX!e#xX!i#xX!k#xX!n#xX!o#xX!p#xX!w#xX!z#xX!{#xX!}#xX#U#xX#Z#xX#]#xX#^#xX#_#xX#`#xX#a#xX#b#xX#c#xX#d#xX#i#xX#j#xX#k#xX#n#xX#o#xX'{#xX~O`%[O!j%YOQ#xXr$OX~OQ%^O~Or%_O~OS#taW#taY#taZ#ta[#tab#taf#tan#tao#tap#taq#tas#taw#ta!U#ta!X#ta!Y#ta![#ta!]#ta!^#ta!`#ta!b#ta!d#ta!e#ta!i#ta!k#ta!w#ta!z#ta!{#ta!}#ta#U#ta#Z#ta#]#ta#^#ta#_#ta#`#ta#a#ta#b#ta#c#ta#d#ta#i#ta#j#ta#k#ta#n#ta#o#ta'{#ta~PVOP$_XS$_XT$_XW$_XX$_XY$_XZ$_X[$_Xa$_Xb$_Xe$_Xf$_Xk$_Xl$pXm$_Xn$_Xo$_Xp$_Xq$_Xs$_Xt$_Xu$_Xw$_Xz$_X{$_X|$_X}$_X!O$_X!P$_X!Q$_X!R$_X!S$_X!T$_X!U$_X!V$_X!X$_X!Y$_X!Z$_X![$_X!]$_X!^$_X!_$_X!`$_X!b$_X!c$_X!d$_X!e$_X!g$_X!i$_X!j$_X!k$_X!m$_X!q$_X!r$_X!s$_X!t$_X!u$_X!w$_X!z$_X!{$_X!}$_X#R$_X#S$_X#U$_X#W$_X#Y$_X#Z$_X#]$_X#^$_X#_$_X#`$_X#a$_X#b$_X#c$_X#d$_X#h$_X#i$_X#j$_X#k$_X#n$_X#o$_X~O^4PO_3cO'{$_X~PJlO'{$uX~P,YOP#sOT#qOX#sOa#sOe#oOk#sOm#sOt#sOu#sO!V#rO!Y#pO!Z#sO!_#sO!c#sO!g#sO!j#lO!k#nO!m#sO#W#sO#Y#sO#h#sOS$cXW$cXY$cXZ$cX[$cXb$cXf$cXn$cXo$cXp$cXq$cXs$cXw$cXz$cX{$cX|$cX}$cX!O$cX!P$cX!Q$cX!R$cX!S$cX!T$cX!U$cX!X$cX!Y$cX![$cX!]$cX!^$cX!`$cX!b$cX!d$cX!e$cX!i$cX!k$cX!q$cX!r$cX!s$cX!t$cX!u$cX!w$cX!z$cX!{$cX!}$cX#R$cX#S$cX#U$cX#Z$cX#]$cX#^$cX#_$cX#`$cX#a$cX#b$cX#c$cX#d$cX#i$cX#j$cX#k$cX#n$cX#o$cXV$cX~O'{$cX~P!!aOz$nO{$nO|$nO}$nO!O$nO!P$nO!Q$nO!R$nO!S$nO!T$nO!q$nO!r$oO!s$nO!t$nO!u$nO#R$nO#S$nOS&mXW&mXY&mXZ&mX[&mXb&mXf&mXn&mXo&mXp&mXq&mXs&mXw&mX!U&mX!X&mX!Y&mX![&mX!]&mX!^&mX!`&mX!b&mX!d&mX!e&mX!i&mX!k&mX!w&mX!z&mX!{&mX!}&mX#U&mX#Z&mX#]&mX#^&mX#_&mX#`&mX#a&mX#b&mX#c&mX#d&mX#i&mX#j&mX#k&mX#n&mX#o&mX~O'{&mX~P!'}O!X%eO!b%cO!i%fO!j%fO!k%fO#]%dO!X#}P!b#}P#]#}P#g#}P~P7YO!V#[O!_#[Ol#}P~OQ%mO~O#P%nO~O!X#YO!b%oO~P4iO^%pOl$pa!x$pa#T$pa`$pa#P$par$pa]$pa~O!b%qO~OP$_XT$_XX$_X]%PXa$_Xe$_Xk$_Xm$_Xt$_Xu$_X!V$_X!Y$_X!Z$_X!_$_X!c$_X!g$_X!j$_X!k$_X!m$_X!x$_X#T$_X#W$_X#Y$_X#h$_X~O^%sO!x$pX#T$pX~P!.ZO!x%uO#T%tO~O!i%xO!j%xO!k%yO~OW%{O]%{O~O!b%|O~P7YO]&OO~O!b%|O~O`&QO!x$}Xj$}X~O!x&SO~O#T&TO!x%RX~O!x&VO~OW&WO]&WO~OW&XO]&XO~O#P$zP~P2aO#P&]O~P2aO!X&_O!b&`O~O!X&cO!b&bO~O!X%eO!b%cO!i%fO!j%fO!k%fO#]%dO~OP#sOX#sOa#sOk#sOm#sOt#sOu#sO!Z#sO!_#sO!c#sO!g#sO!m#sO#W#sO#Y#sO#h#sOj$caz$ca{$ca|$ca}$ca!O$ca!P$ca!Q$ca!R$ca!S$ca!T$ca!q$ca!r$ca!s$ca!t$ca!u$ca#R$ca#S$ca!x$caW$caV$ca#p$caU$ca~O#P$ca#T$ca]$ca`$ca!y$ca#e$ca#O$ca#V$ca~P!3VOW&gO]&gO~OU&hOj&kO~OT#qOe#oO!V#rO!Y#pO!k#nO~O!j&mO~P!6mO!b3{O!{4bO#n4`Oj$uXh$uXi$uX!x$uX#p$uXU$uX~P$tOj&nO~O^%sOl$pX!x$pX#T$pX`$pX#P$pX]$pXr$pX~Ol&pO~OW&sO]&sO`&qO~OW&vO]&vO`&tO~O!b&xO~OW&{O]&{O`&yO~O`&}Or'PO~O]'QO!j#lO#m'RO~P!6mO]'SO!j#lO#m'TO~P!6mO]'UO!j#lO~P!6mOr'VO~O]'WO!j#lO#m'XO~P!6mO^'YO`&TXj&TX#O&TX#Q&TX#X&TX~O`'ZOj&RX#O&RX#Q&RX#X&RX~O!b$aO#]$aO~O#O'^Oj&UP~O!b$aO#]$aOj&RP#Q&RP#X&RP~O!`'dO!b%|O~Oj'jO!b'gO~O]'lO~O!V#[O!_#[O]#}P~OW'oO]'oO~Ol'pO~O!l'rO~P2aOV'sOj&ma~O]'tO~Oj'uO~O]'vO~O^'wO~O!b'xO~O`'yOU$TX!x$TX~OU'{O!x'|O~Oe$zOQ&ya`&yaj&ya]&yav&ya~O!j(PO!k(PO~O!b(QO~Ov$}O`&{aj&{a~Oj(TO~P(YO`(UOj(TO~O#](XO~O](YO~O!b(ZO~O`%[Or$Oau$Oa!v$Oa~O!b(]O~OP#sOX#sOa#sOk#sOm#sOt#sOu#sO!Z#sO!_#sO!c#sO!g#sO!m#sO#W#sO#Y#sO#h#sOS$caW$caY$caZ$ca[$cab$caf$can$cao$cap$caq$cas$caw$caz$ca{$ca|$ca}$ca!O$ca!P$ca!Q$ca!R$ca!S$ca!T$ca!U$ca!X$ca!Y$ca![$ca!]$ca!^$ca!`$ca!b$ca!d$ca!e$ca!i$ca!k$ca!q$ca!r$ca!s$ca!t$ca!u$ca!w$ca!z$ca!{$ca!}$ca#R$ca#S$ca#U$ca#Z$ca#]$ca#^$ca#_$ca#`$ca#a$ca#b$ca#c$ca#d$ca#i$ca#j$ca#k$ca#n$ca#o$caV$ca~O'{$ca~P!@kOS&maW&maY&maZ&ma[&mab&maf&man&mao&map&maq&mas&maw&ma!U&ma!X&ma!Y&ma![&ma!]&ma!^&ma!`&ma!b&ma!d&ma!e&ma!i&ma!k&ma!w&ma!z&ma!{&ma!}&ma#U&ma#Z&ma#]&ma#^&ma#_&ma#`&ma#a&ma#b&ma#c&ma#d&ma#i&ma#j&ma#k&ma#n&ma#o&ma~OV3pO'{&ma~P!EuOe(`O!V$QX!l$QX`$QX#g$QXW$QXS$QXY$QXZ$QX[$QXb$QXf$QXn$QXo$QXp$QXq$QXs$QXw$QX!U$QX!X$QX!Y$QX![$QX!]$QX!^$QX!`$QX!b$QX!d$QX!e$QX!i$QX!k$QX!w$QX!z$QX!{$QX!}$QX#U$QX#Z$QX#]$QX#^$QX#_$QX#`$QX#a$QX#b$QX#c$QX#d$QX#i$QX#j$QX#k$QX#n$QX#o$QX~Ol$QXu$QX!v$QX#P$QXj$QX!x$QX#T$QX#O$QXU$QX]$QX#Q$QX#X$QXr$QXh$QXi$QX#p$QX~P!H{O!X%eO!Y$wO!b(aO!i%fO!j%fO!k%fO#](bOU$TP!x$TP~O!X%eO!b%cO!i(fO!j(fO!k(fO#]%dO~O#g(gO~P!M{O!V(iO!l$PX`$PX#g$PXW$PXS$PXY$PXZ$PX[$PXb$PXf$PXn$PXo$PXp$PXq$PXs$PXw$PX!U$PX!X$PX!Y$PX![$PX!]$PX!^$PX!`$PX!b$PX!d$PX!e$PX!i$PX!k$PX!w$PX!z$PX!{$PX!}$PX#U$PX#Z$PX#]$PX#^$PX#_$PX#`$PX#a$PX#b$PX#c$PX#d$PX#i$PX#j$PX#k$PX#n$PX#o$PX~Ol$PXu$PX!v$PX#P$PX!x$PX#T$PXj$PX#O$PXU$PX]$PX#Q$PX#X$PXr$PXh$PXi$PX#p$PX~P!NhO!l(jOl$pi!x$pi#T$pi`$pi#P$pir$pi]$pi~O#g(lO~P!M{Ol(oO~O!b(pO~O`%[Ou$OX!v$OX~Ou(rO!v(rO~O!x(sO!X']a!b']a#U']a~OQ(tOl$qi!x$qi#T$qi`$qi#P$qir$qi]$qi~O!x(sO#T(uO~O!X$OO!b#}O#P(wO#UiO~O!X$OO!b#}O#P(yO#UiO~O#g({OW$rP]$rP~Od(}OS$tPW$tPY$tPZ$tP[$tPb$tPf$tPn$tPo$tPp$tPq$tPs$tPw$tP!U$tP!X$tP!Y$tP![$tP!]$tP!^$tP!`$tP!b$tP!d$tP!e$tP!i$tP!k$tP!w$tP!z$tP!{$tP!}$tP#U$tP#Z$tP#]$tP#^$tP#_$tP#`$tP#a$tP#b$tP#c$tP#d$tP#i$tP#j$tP#k$tP#n$tP#o$tP#p$tP~O!x$tP~P#(RO])RO^)SO~O!`)TO!b%|O!|#dO!x$}aj$}a~O`)VO!x$}aj$}a~O!x%Ra~P2aO#T)YO!x%Ra~Oj$tP~P#(RO`)^O#P${X~O#P)`O~O`)aO~O!`'dO!b%|O!e)bO~O!y)dO~O`)fOu)hO!l(jO!v)hO~O!j#lOP'saX'saa'saj'sak'sam'sat'sau'saz'sa{'sa|'sa}'sa!O'sa!P'sa!Q'sa!R'sa!S'sa!T'sa!Z'sa!_'sa!c'sa!g'sa!m'sa!q'sa!r'sa!s'sa!t'sa!u'sa#R'sa#S'sa#W'sa#Y'sa#h'sa#P'sa!x'sa#T'saW'sa]'sa`'sa!y'saV'sa#e'sa#O'sa#p'saU'sa#V'sa~P!6mO!b3{O!{4bO#n4`Oh$uPi$uPj$uP~P$tO!h)kO~P2aOU)lOj)nO~O!l(jO#P)oO~OSqOWtOYrOfoOpfOqsOwpO!UlO!XjO!Y{O![xO!]yO!^!TO!`mO!ecO!ibO!kbO!wdO!z!UO!}eO#UiO#]gO#^!SO#_}O#`!QO#a!OO#b!PO#c|O#d!RO#ifO#kzO~O!b)pO#P)rO~P#1pOW)wO])wO`&qO~OW){O]){O`&tO~Ol)}O~OQ*OO~OW*RO]*RO`&yO~O]*TO~O!b*UO#]*UO~O`&}Or*WO~O!b%|O#]*YO~O!b*bO#]*bO~O!`)TO!b%|O!|#dO~O`'ZOj&Ra#O&Ra#Q&Ra#X&Ra~Oj&WP#O&WP~P2aOj&UX#O'pX~O#O'^O~Oj*oO~Oj*tO#Q*qO#X*pO~O]*vO~O`*xOj%YX!x%YX#p%YXU%YX#V%YX~Oj*zO~O]*{O`$_Xj$_X~O`*|Oj&_X~Oj+OO~Oj+OO!b'gO~OW+QO]+QO~O]+RO~OV+UOj&mi~O!j+VO!k+VO~Oj+YO~P(YO!y+]O~O!Y$wO!b$vO#]$vOU$Ta!x$Ta~O`+_OU$Ta!x$Ta~Of+aO~P!2qO!x+cO~Oe$zO~O!b+dO#P+fO~O`)^O#P+iO~O`+jO#P+lO~Ob+oO!a+pO!b!fO#[!hO#h!hO#j+nO~Oj+rO~P#:zO!j#lOP'saS'saW'saX'saY'saZ'sa['saa'sab'saf'sak'sam'san'sao'sap'saq'sas'sat'sau'saw'saz'sa{'sa|'sa}'sa!O'sa!P'sa!Q'sa!R'sa!S'sa!T'sa!U'sa!X'sa!Y'sa!Z'sa!['sa!]'sa!^'sa!_'sa!`'sa!b'sa!c'sa!d'sa!e'sa!g'sa!i'sa!k'sa!m'sa!q'sa!r'sa!s'sa!t'sa!u'sa!w'sa!z'sa!{'sa!}'sa#R'sa#S'sa#U'sa#W'sa#Y'sa#Z'sa#]'sa#^'sa#_'sa#`'sa#a'sa#b'sa#c'sa#d'sa#h'sa#i'sa#j'sa#k'sa#n'sa#o'sa'{'saV'sa~P!6mOS&miW&miY&miZ&mi[&mib&mif&min&mio&mip&miq&mis&miw&mi!U&mi!X&mi!Y&mi![&mi!]&mi!^&mi!`&mi!b&mi!d&mi!e&mi!i&mi!k&mi!w&mi!z&mi!{&mi!}&mi#U&mi#Z&mi#]&mi#^&mi#_&mi#`&mi#a&mi#b&mi#c&mi#d&mi#i&mi#j&mi#k&mi#n&mi#o&mi~OV3tO'{&mi~P#@rO!b+wO~Oe(`O!V$QX!l$QX`$QX#g$QX~O^'wO!x$QX#T$QX~P#C}O^'wO!l$RX!x$RX#T$RX`$RX#g$RX~O!l(jO!x+zO#T+xO~O`)fO!l(jO#g$YXu$YX!v$YX~O!X%eO!Y$wO!b(aO!i(fO!j(fO!k(fO#](bO#g(gO~O#g,PO~O!j,RO!k,RO~O`)fO!l(jO#g$YXS&qqW&qqY&qqZ&qq[&qqb&qqf&qqn&qqo&qqp&qqq&qqs&qqw&qq!U&qq!X&qq!Y&qq![&qq!]&qq!^&qq!`&qq!b&qq!d&qq!e&qq!i&qq!k&qq!w&qq!z&qq!{&qq!}&qq#U&qq#Z&qq#]&qq#^&qq#_&qq#`&qq#a&qq#b&qq#c&qq#d&qq#i&qq#j&qq#k&qq#n&qq#o&qq~Oj&qqh&qqi&qq!x&qq#p&qqU&qq~P#FhO#g,TO~O!l(jOl$pq!x$pq#T$pq`$pq#P$pqr$pq]$pq~OQ,VOl$qq!x$qq#T$qq`$qq#P$qqr$qq]$qq~O!x,XO!X']a!b']a#U']a~O#T,YO~O`,ZO#P,]O~O`,ZO#P,_O~O#],aO~O!b3{O!{4bO#n4`O!x$uP#p$uP~P$tOW,cO],cO~O!`)TO!b%|O!|#dO!x$}ij$}i~O!x%Ri~P2aO!b3{O!{4bO#n4`Oj$uP#p$uP~P$tO`)^O#P${a~O!x,mO~O!x,nO~O!x,oO~O`)fOu,rO!v,rO~Oh,wOi,sOj,vO~O#e,xO~O!h,zO~P2aOP$_XT$_XX$_Xa$_Xe$_Xk$_Xm$_Xt$_Xu$_X!V$_X!Y$_X!Z$_X!_$_X!c$_X!g$_X!j$_X!k$_X!m$_X#W$_X#Y$_X#h$_X~O^%sO`$_Xr$pX#P$_X~P#N}Or,}O~O`-PO#P-RO~Oj-TO~Oj-VO~O!b-XO~Oj-ZO~O!y%uP~P2aOj-_O!j#lO~P!6mO]-`O^-aO~O`-bOj%xX~Oj-eO~O]-gO`,ZO~Oj-hO~O]-jO`,ZO~OR-kOc-kO~O`-lOj-nO~Oj-oO!j#lO~P!6mOj-pO~O]-rO`,ZO~O!l(jO`&Tij&Ti#O&Ti#Q&Ti#X&Ti~O`'ZO~O`-sOj&WX#O&WX~Oj&Ua#O'pX~O!b-xO#]-xO~Oj&ZX#Q'rX#X'rX~Oj-{O~Oj%Ya!x%Ya#p%YaU%Ya#V%Ya~O!`'dO!b%|O~P$'RO`.PO~P$'RO`*|Oj&_a~Oj.UO~OU.YO!b.WO#V.]Oj&iP#p&iP~Oj.`O~Oj.cO~O`.dOj.fO~O!l(jOU$Ui`$Ui!x$Ui#P$Ui~O^.gO~O!Y$wO!b$vO#]$vOU$Ti!x$Ti~O!x$Va~P!2qO!l(jO!x$Va~O`.jO#P.kO~O!b.lO~O`)^O#P.nO~OQ.oO~O#].pO~O`+jO#P.rO~O`.vOj.xO~O'{$QX~P!H{O'{&qq~P#FhO'{$PX~P!NhO!x.|O~P!2qO!x.|O#T.}O~O`)fO#g$Yau$Ya!v$Ya~O`.hO#P$ZX~O#P/QO~O!l(jO#P/RO~Ou/TO!v/TO~O!b#WO~O!l(jOS&raW&raY&raZ&ra[&rab&raf&ran&rao&rap&raq&ras&raw&ra!U&ra!X&ra!Y&ra![&ra!]&ra!^&ra!`&ra!b&ra!d&ra!e&ra!i&ra!k&ra!w&ra!z&ra!{&ra!}&ra#U&ra#Z&ra#]&ra#^&ra#_&ra#`&ra#a&ra#b&ra#c&ra#d&ra#i&ra#j&ra#k&ra#n&ra#o&ra~Oj&rah&rai&ra!x&ra#p&raU&ra~P$,xO!l(jOS#|yW#|yY#|yZ#|y[#|yb#|yf#|yn#|yo#|yp#|yq#|ys#|yw#|y!U#|y!X#|y!Y#|y![#|y!]#|y!^#|y!`#|y!b#|y!d#|y!e#|y!i#|y!k#|y!w#|y!z#|y!{#|y!}#|y#U#|y#Z#|y#]#|y#^#|y#_#|y#`#|y#a#|y#b#|y#c#|y#d#|y#i#|y#j#|y#k#|y#n#|y#o#|y~Oj#|yh#|yi#|y!x#|y#p#|yU#|y~P$0_OQ/XOl$qy!x$qy#T$qy`$qy#P$qyr$qy]$qy~O`,ZO#P/[O~O`,ZO#P/]O~O!l(jOW$ra]$ra~O#p/^O!x$vP~O]/aO!l(jO~O#p/^Oj$vP~O`)^O#P/eO~O!l(jO`'Zau'Za!v'Za#g'Za~Oh/iOi,sOj/hO~O!b3{O!{4bO#n4`OU$uPj$uP~P$tOj/lO~OW/nO]/nO~OW/pO]/pO~O`-PO#P/sO~Oj/uO~Oj/vO~O!l(jOW%qq]%qq`%qq~Oj/wO~O`/xO!y%uX~O!y/zO~Oj/{O!j#lO~P!6mOj%xa!b%ya#]%ya~O`0POj%xa~O]0RO`,ZO~O]0TO`,ZO~O`-lOj0XO~O]0YO`,ZO~O`-sOj&Wa#O&Wa~O!j#lOj&[a#Q&[a#X&[a~P!6mO#m0]O~Oj&Za#Q'rX#X'rX~OW0_O]0_O~O!`'dO!b%|Oj%Yi!x%Yi#p%YiU%Yi#V%Yi~O!j0bO#q0dOU&gPj&gP#V&gP#p&gP~O!b0fO~OU.YO#V.]Oj&iP#p&iP~O#P0mO~Oj0nO~P(YO`0oOj0nO~O!Y$wO!b$vO#]$vO~O!l(jO!x$Vi~O`.jO#P0qO~OQ0sO~O!b0tO~Ov$}O`'Saj'Sa~Oj0wO~P#:zO`0xOj0wO~O'{&ra~P$,xO'{#|y~P$0_O!l(jO!x'[a#T'[a~O!x0{O~P!2qO`.hO#P$Za~O!l(jO#P0}O~O#P1OO~O!l(jOS&riW&riY&riZ&ri[&rib&rif&rin&rio&rip&riq&ris&riw&ri!U&ri!X&ri!Y&ri![&ri!]&ri!^&ri!`&ri!b&ri!d&ri!e&ri!i&ri!k&ri!w&ri!z&ri!{&ri!}&ri#U&ri#Z&ri#]&ri#^&ri#_&ri#`&ri#a&ri#b&ri#c&ri#d&ri#i&ri#j&ri#k&ri#n&ri#o&ri~Oj&rih&rii&ri!x&ri#p&riU&ri~P$>{O!b3{O!{4bO#n4`O!x$uPj$uP~P$tO!x1RO~Oj1RO~Oj1UO~O`)^O#P1VO~O]1WO~Oj1YO~Oj1ZO~OU1[Oj1_O~OW1bO]1bO~O!y%ua~P2aO`1cO!y%ua~OP#sOX#sOa#sOk#sOm#sOt#sOu#sO!Z#sO!_#sO!c#sO!f1dO!g#sO!j#lO!m#sO#W#sO#Y#sO#h#sO`$cXj$cX~P!6mO]1eO!l(jO~Oj%xi!b%ya#]%ya~O`1fO~Oj1hO~Oj1jO~Oj1lO~O`-sO~O!X$OO!b#}O!|1qO#P1rO#UiO~Oj1wO~Oj1zO~P(YO!l(jOU$Uy`$Uy!x$Uy#P$Uy~O`.jO~O!b1{O~Oj1|O~P#:zO'{&ri~P$>{Oj2RO~Og2TO!b2SO~OU2UOj2WO~Oj2XO~OW2YO]2YO~O!y%ui~P2aO!b2[O#]2[O~Oj2^O~Oj2_O~Oj2`O~O!j#lOj&[q#Q&[q#X&[q~P!6mOj2bO~O`2dO#P2fO~Oj2gO~OV2iOj&m!Z~OS&m!ZW&m!ZY&m!ZZ&m!Z[&m!Zb&m!Zf&m!Zn&m!Zo&m!Zp&m!Zq&m!Zs&m!Zw&m!Z!U&m!Z!X&m!Z!Y&m!Z![&m!Z!]&m!Z!^&m!Z!`&m!Z!b&m!Z!d&m!Z!e&m!Z!i&m!Z!k&m!Z!w&m!Z!z&m!Z!{&m!Z!}&m!Z#U&m!Z#Z&m!Z#]&m!Z#^&m!Z#_&m!Z#`&m!Z#a&m!Z#b&m!Z#c&m!Z#d&m!Z#i&m!Z#j&m!Z#k&m!Z#n&m!Z#o&m!Z~OV3yO'{&m!Z~P$JcOj2jO~O!j2kO#f2lO~O#f2nO~Og2oO!b2SO~Oj2rO~OP#sOX#sOa#sOk#sOm#sOt#sOu#sO!Z#sO!_#sO!c#sO!f2sO!g#sO!j#lO!m#sO#W#sO#Y#sO#h#sO`$cXj$cX~P!6mO!X$OO!b#}O!|1qO#UiO~O`2dO#P2wO~Oj2xO~O!X$OO!b#}O!|2{O#P2|O#UiO~O#f3PO~O#f3RO~Oj3SO~O!b3TO#]3TO~Oj3UO~O`3WO#P3YO~Oj3[O~O!X$OO!b#}O!|2{O#UiO~O`3WO#P3`O~Oj3aO~Oj$cXh$cXi$cX!x$cX#p$cXU$cX~P!!aO!l4gO~P2aO!l4hO~P2aO!X%eO!b+tO!i(fO!j(fO!k(fO#]%dO#g3rO~O!j#lOP'saS'saW'saX'saY'saZ'sa['saa'sab'saf'saj'sak'sam'san'sao'sap'saq'sas'sat'sau'saw'saz'sa{'sa|'sa}'sa!O'sa!P'sa!Q'sa!R'sa!S'sa!T'sa!U'sa!X'sa!Y'sa!Z'sa!['sa!]'sa!^'sa!_'sa!`'sa!b'sa!c'sa!d'sa!e'sa!g'sa!i'sa!k'sa!m'sa!q'sa!r'sa!s'sa!t'sa!u'sa!w'sa!z'sa!{'sa!}'sa#R'sa#S'sa#U'sa#W'sa#Y'sa#Z'sa#]'sa#^'sa#_'sa#`'sa#a'sa#b'sa#c'sa#d'sa#h'sa#i'sa#j'sa#k'sa#n'sa#o'sah'sai'saV'sa!x'sa#p'saU'sa~P!6mO!X%eO!b+tO!i%fO!j%fO!k%fO#]%dO~O^#SO_3dOj$_Xh$_Xi$_X!x$_X#p$_XU$_X~PJlOl3fO~Ol3gO~Oj&mXh&mXi&mX!x&mX#p&mXU&mX~P!'}O!V#[O!_#[O!X#}P!b#}P!i#}P!j#}P!k#}P#]#}P#g#}P~P!2qOj$cah$cai$ca!x$ca#p$caU$ca~P!@kOl3lO~Ol3mO~Ol3nO~Ol3oO~OV3qOj&mah&mai&ma!x&ma#p&maU&ma~P!EuOl3sO~OV3uOj&mih&mii&mi!x&mi#p&miU&mi~P#@rO#g3vO~O#P3wO~O#P3xO~OV3zOj&m!Zh&m!Zi&m!Z!x&m!Z#p&m!ZU&m!Z~P$JcO!b4cO~O!j4dO!k4dO~O!j4eO!k4eO~O",
  goto: "!.t'{PPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPP'|(P(S(`(`(f(l(r)k*b+O+U-P-v.k/c/g/s-v/v0Q0Z-v-P-v0^-v)k)k3Q7c:q:q=]=]=]=]=]:q?w@]@`B^CyE]@]EiE{HP:q:qHlIQIU:qIYIgIs:qJi:q:q:q:q:q:qJmJ|:q:qKY:qK^:qKbKfKi:qKo:q:q:qKuK{L|N_:q:q! Y! `! `:q! d! g:q:q! j! s! y:q:q!!R:q:q:q!!X!!_!!d!!k!!n!!t!!w:q!!{!#O:q!#U!#d!#j)k)k!#q!#t!#z!$O!$U!$^!$d)k)k)k)k!$n!$w)k)k!%Q(l(l!%U!%c!%l!&X!&b!%c!%c!&}!%c(f!'T!']!']!']!']!'c!'i!'o!'y!(Q!([!(h!(n!(u!)]!*V!*i!*o!*u!*{!+R!+X!+_!+e!+k!+q!+w!+}!,T!,]!,c!,j!,p!,v!,|!-^!-d!-j!-t!-z!.d!.nR]OR[OQ!tVQ!wWQ#R^R(]%_X!sVW^%_XYOZ[!zXTOZ[!zQ!aQ!g!|]t!_!}#z&g&s&v&{'o't)O)[)])k)w){*R,w,x,z.V/^/`/i/p1W1b1n2Y2l2n3P3R!i!`Q]t!_!}#z&g&s&v&{'o't)O)[)])k)w){*R,w,x,z.V/^/`/i/p1W1b1n2Y2l2n3P3R`#`jlm#Y#b$j%}*wQ%j#SQ%l#UQ&w$TQ'n$kQ3j4PR4X4cQ!xWR%r#[U%h#S%s4PQ&d#rQ&l#xQ(c%eU(d%f(f(iQ(k%jQ(q%pQ*g'YQ+['wQ+b'{Q+u3jQ,O(gQ,S(lQ,U(oQ,`({Q,e)SQ,p)fQ-W)}Q.i+aQ.y3rQ.z3sU.{+x.}0|Q/S,PQ/V,TQ0O-aQ0p.gR0z3v![%g#S#r#x%e%f%j%p%s'Y'w'{(f(g(i(l(o({)S)f)}+a+x,P,T-a.g.}0|4PX+v3j3r3s3v!e%i#S#r#x%e%f%j%p%s'Y'w'{(f(g(i(l(o({)S)f)}+a+x,P,T-a.g.}0|3j3r3s3v4PQ!eR!e%i#S#r#x%e%f%j%p%s'Y'w'{(f(g(i(l(o({)S)f)}+a+x,P,T-a.g.}0|3j3r3s3v4PT$y!d%eS$x!d%eU+^'y+_.hR+|(fR'}$yS(h%f(fQ(m%jR4Z3jW(e%f%j(f3jR,Q(iR+}(f&Q!VQ]bjpst}!O!P!R!W!Z!_!}#T#Y#l#n#p#t#z#|$Y$p%X&O&T&g&h&m&p&s&v&{'P'S'V'^'o'p's't)O)R)Y)[)])^)a)k)l)o)w){*R*T*W*k*p*v*{+U+V,g,s,w,x,z,{,}-`-j.V/^/`/a/i/p/x0T0]0m1W1b1c1e1n2Y2i2l2n3P3R3c3d3e3f3g3h3i3l3m3n3o3p3q3t3u3w3x3y3z4Q4d4eU'h$h'l*|R/U,RQ!]QS#P]!}Q#XbS#hj#YQ#vpQ$i!WQ$l!ZU%k#T3c3dS&Y#l&mQ&^#nQ&a#pU&o#|3f3gQ&|$YQ'q$pQ(W%XQ(_3hQ)Q&OU)X&T)Y,gU)j&h)l,{U)t&p3l3mQ*`'SQ*i'^U+T'p3n3oU+W's3p3qQ,d)RU,j)^/x1cQ,l)aQ,|)oQ-[*TQ-t*kQ-|*vQ.R*{U.a+U3t3uQ.b+VQ/f,sQ/o,}Q/}-`Q0U-jQ1T/aQ1i0TQ1y0mQ2O3wQ2[1eU2y2i3y3z!b4Ot!_#z&g&s&v&{'o't)O)[)])k)w){*R,w,x,z.V/^/`/i/p1W1b1n2Y2l2n3P3RQ4Y3iQ4[4dQ4]4eR4^3x#UnQbjp!W!Z#T#Y#l#n#p#|$Y$p%X&O&T&h&m&p'S'^'p's)R)Y)^)a)l)o*T*k*v*{+U+V,g,s,{,}-j/a/x0T0m1c2i4d4ef#O]!}3c3f3h3l3n3p3t3w3yQ#ysQ$[}Q$]!OQ$^!PQ$`!RQ&e#tQ(^3eQ*X'PQ*d'VQ-^*WQ-w*pQ/|-`Q1m0]Q2]1e!t3bt!_#z&g&s&v&{'o't)O)[)])k)w){*R,w,x,z.V/^/`/i/p1W1b1n2Y2l2n3P3R3d3g3i3m3o3q3u3x3zR3k4Q&R!VQ]bjpst}!O!P!R!W!Z!_!}#T#Y#l#n#p#t#z#|$Y$p%X&O&T&g&h&m&p&s&v&{'P'S'V'^'o'p's't)O)R)Y)[)])^)a)k)l)o)w){*R*T*W*k*p*v*{+U+V,g,s,w,x,z,{,}-`-j.V/^/`/a/i/p/x0T0]0m1W1b1c1e1n2Y2i2l2n3P3R3c3d3e3f3g3h3i3l3m3n3o3p3q3t3u3w3x3y3z4Q4d4e&RhQ]bjpst}!O!P!R!W!Z!_!}#T#Y#l#n#p#t#z#|$Y$p%X&O&T&g&h&m&p&s&v&{'P'S'V'^'o'p's't)O)R)Y)[)])^)a)k)l)o)w){*R*T*W*k*p*v*{+U+V,g,s,w,x,z,{,}-`-j.V/^/`/a/i/p/x0T0]0m1W1b1c1e1n2Y2i2l2n3P3R3c3d3e3f3g3h3i3l3m3n3o3p3q3t3u3w3x3y3z4Q4d4eS#aj#YQ#jlS#km#bQ'm$jQ)P%}R-}*wR%z#`!|uQ]twxy![!_!}#z&g&q&s&t&v&{'o't)O)[)])k)w){*R,w,x,z.V/^/`/i/p1W1b1n2Y2l2n3P3R4_4`4a4bS#^j$OQ%v#_Q(x%xQ(z%yS)q&m-PQ*_'RQ*a'TQ*f'XQ/Y,ZS1p0b2dQ2c1qS2z2k3WR3V2{#pkQ]jtwxy![!_!}#_#z$O%x%y&g&m&q&s&t&v&{'R'T'X'o't)O)[)])k)w){*R,Z,w,x,z-P.V/^/`/i/p0b1W1b1n1q2Y2d2k2l2n2{3P3R3W4_4`4a4bQ,W(tQ/W,VR1P/X#qkQ]jtwxy![!_!}#_#z$O%x%y&g&m&q&s&t&v&{'R'T'X'o't)O)[)])k)w){*R,Z,w,x,z-P.V/^/`/i/p0b1W1b1n1q2Y2d2k2l2n2{3P3R3W4_4`4a4bQ(|%zQ-O)rQ/t-RR1a/sQ)O%{Q)[&WQ)]&XQ.V+QQ/`,cR1n0_Q#Q]Q#{tQ$s!_Q)i&gQ)x&sQ)|&vQ*S&{Q+S'oQ+X'tQ,b)OQ,h)[Q,i)]Q,y)kQ-S)wQ-U){Q-Y*RQ/j,wQ/k,xQ/m,zQ0a.VQ1Q/^Q1S/`Q1X/iQ1`/pQ2Q1WQ2Z1bQ2a1nQ2q2YQ3O2lQ3Q2nQ3Z3PR3]3RQ/_,bQ/b,hQ/c,iQ0k.^Q1o0aQ1v0iQ2P1SQ2h1xR2t2au#mn#O#y$[$]$^$`&e(^*X*d-^-w/|1m2]3b3kT&[#l&mT&Z#l&mS#fj#YQ*e'WQ0Z-rR1k0YY#ej#Y'W-r0YV)U&Q)V,f`#cj#Y&Q'W)V,f-r0YS%}#b)TQ&P#d`'c$g&_&c*x.P.]0`0dW*Y'Q*]-g0RR*w'dT#ij#YQ'f$gQ)c&_Q)e&cQ0j.]R1t0dY'e$g&_&c.]0dV.O*x.P0`T,t)i,uT&i#w&jT1]/n1^R2m2SQ2}2kR3^3WQ)s&mR/q-PQ$RxR)u&q!h!`Q]t!_!}#z&g&s&v&{'o't)O)[)])k)w){*R,w,x,z.V/^/`/i/p1W1b1n2Y2l2n3P3RS$Qx&qQ$SyR)y&tYvQxy&q&tQ$PwQ$m![S3|]!}!b3}t!_#z&g&s&v&{'o't)O)[)])k)w){*R,w,x,z.V/^/`/i/p1W1b1n2Y2l2n3P3RQ4S4_Q4T4`Q4U4aR4V4b!h!`Q]t!_!}#z&g&s&v&{'o't)O)[)])k)w){*R,w,x,z.V/^/`/i/p1W1b1n2Y2l2n3P3RT$Qx&qQ$WzR*P&yT$Vz&yR$Y{R-]*TQ*^'QQ0S-gR1g0RX*['Q*]-g0RU*Z'Q-g0RR-c*]Q*c'UR0V-lQ$e!SR'b$fV$c!S$d$fS$b!S$fR'[$dR'a$eQ'_$eR*m'`R*l'^T*j'^*kR*u'bQ*r'bR-y*sW#tn#u/|2]S3e#O%aT4Q3b4RQ'k$hR+P'lS'i$h'lR.S*|R._+RQ.X+RR0g.YT0c.W0fQ1s0bR2u2dS0e.W.XT1u0f0gX.Z+R.[._0lQ.^+RS0i.[._R1x0lQ$p!]Q3h#PR3i4OQ$q!]Q%b#PR4W4OT(n%j3jQ!pSY(S%U(U+g.d0oR+Z'v_!nS%U'v(U+g.d0o^!jS%U'v(U+g.d0oQ%Q!kQ%T!mW+m(Y.v0x1}Q.s+nR.u+pQ%O!hQ(R%SR0u.tn!iS!k!m%U'v(U(Y+g+n+p.d.v0o0x1}Q$u!cS%R!l+oR%Z!uQ%S!lR.t+oQ+s(YV0v.v0x1}X+q(Y.v0x1}XXOZ[!zQ+k(XR.q+kQZOS!yZ!zR!z[S%]!v%qR([%]Q'z$xS+`'z/PR/P+|Q)g&dU+{(d(k+uT,q)g+{Q+y(cR/O+yS#_j$OR%w#_Q,[(xQ,^(zQ-f*_Q-i*aQ-q*fZ/Z,[,^-f-i-qQ!}]!`#zt!_&g&s&v&{'o't)O)[)])k)w){*R,w,x,z.V/^/`/i/p1W1b1n2Y2l2n3P3RT%`!}#zQ)_&YQ+h(WW,k)_+h/d/yQ/d,lR/y-[Q&R#eR)W&RQ&U#hR)Z&UQ*y'eR.Q*yQ,u)iR/g,uQ&j#wR)m&jQ1^/nR2V1^Q3X2}R3_3XQ-Q)sR/r-QQ&r$RR)v&rQ&u$SR)z&uQ&z$WR*Q&zQ'O$ZR*V'OU*]'Q-g0RR-d*]Q-m*cR0W-mS$d!S$fR']$dQ'`$eR*n'`Q*k'^R-u*kQ*s'bR-z*sU#un/|2]Q%a#OU&f#u%a4RR4R3bQ*}'iR.T*}Q2e1sR2v2eQ.[+RS0h.[0lR0l._Q+e(PR.m+ev!gS!c!k!l!m!u%U'v(U(Y+g+n+o+p.d.v0o0x1}R$|!gQ%V!pS(V%V.eR.e+ZQ.w+sR0y.w",
  nodeNames: "⚠ AND AS ASCENDING ASK BANG BAR BECAUSE BLOCK CARET CASES CHECK CHECKCOLON COLON COLONCOLON COLONEQUALS COMMA DASH DATA DESCENDING DOC DOT DOTDOTDOT ELSE ELSECOLON ELSEIF END EQUALEQUAL EQUALS EQUALTILDE EXAMPLES EXAMPLESCOLON FALSE FOR FROM FUN GEQ GT HIDING IF IMPORT INCLUDE IS ISEQUALEQUAL ISEQUALTILDE ISNOT ISNOTEQUALEQUAL ISNOTEQUALTILDE ISNOTROUGHLY ISNOTSPACESHIP ISROUGHLY ISSPACESHIP LAM LANGLE LAZY LBRACE LBRACK LEQ LET LETREC LOAD_TABLE LT METHOD MODULE NAME NEQ NEWTYPE NUMBER OF OR OTHERWISECOLON PARENAFTERBRACE PARENNOSPACE PARENSPACE PERCENT PLUS PROVIDE PROVIDECOLON PROVIDE_TYPES RAISES RAISESNOT RAISESOTHER RAISESSATISFIES RAISESVIOLATES RANGLE RATIONAL RBRACE RBRACK REACTOR REC REF ROUGHRATIONAL ROW RPAREN SANITIZE SATISFIES SATISFIESNOT SEMI SHADOW SHARING SLASH SOURCECOLON SPACESHIP SPY STAR STRING TABLE TABLE_EXTEND TABLE_EXTRACT TABLE_FILTER TABLE_ORDER TABLE_SELECT TABLE_UPDATE THENCOLON THICKARROW THINARROW TIMES TRUE TYPE TYPE_LET USE USING VAR WHEN WHERE WITH Space Program Prelude Use_stmt Import_source Import_special Import_name Provide_stmt Provide_vals_stmt Stmt Type_expr Ty_params Comma_names Ann Name_ann String_ann Record_ann Trailing_opt_comma_ann_field Ann_field Row_tail Arrow_ann Arrow_ann_args Comma_anns Comma_ann_field App_ann Dot_ann Pred_ann Id_expr Tuple_ann Newtype_expr Spy_stmt Binop_expr Expr Paren_expr Prim_expr Num_expr Frac_expr Rfrac_expr Bool_expr String_expr Lambda_expr Fun_header Args Binding Name_binding Tuple_binding Return_ann Bad_args Doc_string Block Where_clause Method_expr App_expr App_args Opt_comma_binops Comma_binops Obj_expr Obj_fields Obj_field Key Tuple_expr Tuple_fields Tuple_get Dot_expr Template_expr Bracket_expr Get_bang_expr Update_expr Fields Field Extend_expr If_expr Else_if If_pipe_expr If_pipe_branch Cases_expr Cases_branch Cases_args Cases_binding For_expr For_bind User_block_expr Inst_expr Multi_let_expr Let_binding Let_expr Toplevel_binding Var_expr Letrec_expr Type_let_expr Type_let_bind Type_bind Newtype_bind Construct_expr Construct_modifier Trailing_opt_comma_binops Table_select Table_extend Table_extend_fields List_table_extend_field Table_extend_field Table_filter Table_order Column_order Table_extract Table_update Table_expr Table_headers List_table_header Table_header Table_rows Table_row Table_items List_table_item Load_table_expr Load_table_specs Load_table_spec Reactor_expr Binop Spy_contents Spy_field Fun_expr Data_expr First_data_variant Variant_constructor Variant_members Variant_member Data_with Data_variant Data_sharing When_expr Rec_expr Assign_expr Check_test Check_op Check_op_postfix Check_expr Contract_stmt Noparen_arrow_ann Provide_types_stmt Provide_block Provide_spec Provide_name_spec Name_spec Hiding_spec Module_ref Provide_type_spec Provide_data_spec Data_name_spec Provide_module_spec Import_stmt Include_spec Include_name_spec Include_type_spec Include_data_spec Include_module_spec Resource_stmt",
  maxTerm: 320,
  skippedNodes: [0,126],
  repeatNodeCount: 36,
  tokenData: "RORO",
  tokenizers: [0, pyretTokens],
  topRules: {"Program":[0,127]},
  tokenPrec: 0
})

  return module.exports;
})(fakeRequire);

var baseTermsMod = (function() {
  var module = { exports: {} };
  var exports = module.exports;

module.exports = {
  AND: 1,
  AS: 2,
  ASCENDING: 3,
  ASK: 4,
  BANG: 5,
  BAR: 6,
  BECAUSE: 7,
  BLOCK: 8,
  CARET: 9,
  CASES: 10,
  CHECK: 11,
  CHECKCOLON: 12,
  COLON: 13,
  COLONCOLON: 14,
  COLONEQUALS: 15,
  COMMA: 16,
  DASH: 17,
  DATA: 18,
  DESCENDING: 19,
  DOC: 20,
  DOT: 21,
  DOTDOTDOT: 22,
  ELSE: 23,
  ELSECOLON: 24,
  ELSEIF: 25,
  END: 26,
  EQUALEQUAL: 27,
  EQUALS: 28,
  EQUALTILDE: 29,
  EXAMPLES: 30,
  EXAMPLESCOLON: 31,
  FALSE: 32,
  FOR: 33,
  FROM: 34,
  FUN: 35,
  GEQ: 36,
  GT: 37,
  HIDING: 38,
  IF: 39,
  IMPORT: 40,
  INCLUDE: 41,
  IS: 42,
  ISEQUALEQUAL: 43,
  ISEQUALTILDE: 44,
  ISNOT: 45,
  ISNOTEQUALEQUAL: 46,
  ISNOTEQUALTILDE: 47,
  ISNOTROUGHLY: 48,
  ISNOTSPACESHIP: 49,
  ISROUGHLY: 50,
  ISSPACESHIP: 51,
  LAM: 52,
  LANGLE: 53,
  LAZY: 54,
  LBRACE: 55,
  LBRACK: 56,
  LEQ: 57,
  LET: 58,
  LETREC: 59,
  LOAD_TABLE: 60,
  LT: 61,
  METHOD: 62,
  MODULE: 63,
  NAME: 64,
  NEQ: 65,
  NEWTYPE: 66,
  NUMBER: 67,
  OF: 68,
  OR: 69,
  OTHERWISECOLON: 70,
  PARENAFTERBRACE: 71,
  PARENNOSPACE: 72,
  PARENSPACE: 73,
  PERCENT: 74,
  PLUS: 75,
  PROVIDE: 76,
  PROVIDECOLON: 77,
  PROVIDE_TYPES: 78,
  RAISES: 79,
  RAISESNOT: 80,
  RAISESOTHER: 81,
  RAISESSATISFIES: 82,
  RAISESVIOLATES: 83,
  RANGLE: 84,
  RATIONAL: 85,
  RBRACE: 86,
  RBRACK: 87,
  REACTOR: 88,
  REC: 89,
  REF: 90,
  ROUGHRATIONAL: 91,
  ROW: 92,
  RPAREN: 93,
  SANITIZE: 94,
  SATISFIES: 95,
  SATISFIESNOT: 96,
  SEMI: 97,
  SHADOW: 98,
  SHARING: 99,
  SLASH: 100,
  SOURCECOLON: 101,
  SPACESHIP: 102,
  SPY: 103,
  STAR: 104,
  STRING: 105,
  TABLE: 106,
  TABLE_EXTEND: 107,
  TABLE_EXTRACT: 108,
  TABLE_FILTER: 109,
  TABLE_ORDER: 110,
  TABLE_SELECT: 111,
  TABLE_UPDATE: 112,
  THENCOLON: 113,
  THICKARROW: 114,
  THINARROW: 115,
  TIMES: 116,
  TRUE: 117,
  TYPE: 118,
  TYPE_LET: 119,
  USE: 120,
  USING: 121,
  VAR: 122,
  WHEN: 123,
  WHERE: 124,
  WITH: 125,
  Space: 126,
  Program: 127,
  Prelude: 128,
  Use_stmt: 129,
  Import_source: 130,
  Import_special: 131,
  Import_name: 132,
  Provide_stmt: 133,
  Provide_vals_stmt: 134,
  Stmt: 135,
  Type_expr: 136,
  Ty_params: 137,
  Comma_names: 138,
  Ann: 139,
  Name_ann: 140,
  Record_ann: 141,
  Trailing_opt_comma_ann_field: 142,
  Ann_field: 143,
  Arrow_ann: 144,
  Arrow_ann_args: 145,
  Comma_anns: 146,
  Comma_ann_field: 147,
  App_ann: 148,
  Dot_ann: 149,
  Pred_ann: 150,
  Id_expr: 151,
  Tuple_ann: 152,
  Newtype_expr: 153,
  Spy_stmt: 154,
  Binop_expr: 155,
  Expr: 156,
  Paren_expr: 157,
  Prim_expr: 158,
  Num_expr: 159,
  Frac_expr: 160,
  Rfrac_expr: 161,
  Bool_expr: 162,
  String_expr: 163,
  Lambda_expr: 164,
  Fun_header: 165,
  Args: 166,
  Binding: 167,
  Name_binding: 168,
  Tuple_binding: 169,
  Return_ann: 170,
  Bad_args: 171,
  Doc_string: 172,
  Block: 173,
  Where_clause: 174,
  Method_expr: 175,
  App_expr: 176,
  App_args: 177,
  Opt_comma_binops: 178,
  Comma_binops: 179,
  Obj_expr: 180,
  Obj_fields: 181,
  Obj_field: 182,
  Key: 183,
  Tuple_expr: 184,
  Tuple_fields: 185,
  Tuple_get: 186,
  Dot_expr: 187,
  Template_expr: 188,
  Bracket_expr: 189,
  Get_bang_expr: 190,
  Update_expr: 191,
  Fields: 192,
  Field: 193,
  Extend_expr: 194,
  If_expr: 195,
  Else_if: 196,
  If_pipe_expr: 197,
  If_pipe_branch: 198,
  Cases_expr: 199,
  Cases_branch: 200,
  Cases_args: 201,
  Cases_binding: 202,
  For_expr: 203,
  For_bind: 204,
  User_block_expr: 205,
  Inst_expr: 206,
  Multi_let_expr: 207,
  Let_binding: 208,
  Let_expr: 209,
  Toplevel_binding: 210,
  Var_expr: 211,
  Letrec_expr: 212,
  Type_let_expr: 213,
  Type_let_bind: 214,
  Type_bind: 215,
  Newtype_bind: 216,
  Construct_expr: 217,
  Construct_modifier: 218,
  Trailing_opt_comma_binops: 219,
  Table_select: 220,
  Table_extend: 221,
  Table_extend_fields: 222,
  List_table_extend_field: 223,
  Table_extend_field: 224,
  Table_filter: 225,
  Table_order: 226,
  Column_order: 227,
  Table_extract: 228,
  Table_update: 229,
  Table_expr: 230,
  Table_headers: 231,
  List_table_header: 232,
  Table_header: 233,
  Table_rows: 234,
  Table_row: 235,
  Table_items: 236,
  List_table_item: 237,
  Load_table_expr: 238,
  Load_table_specs: 239,
  Load_table_spec: 240,
  Reactor_expr: 241,
  Binop: 242,
  Spy_contents: 243,
  Spy_field: 244,
  Fun_expr: 245,
  Data_expr: 246,
  First_data_variant: 247,
  Variant_constructor: 248,
  Variant_members: 249,
  Variant_member: 250,
  Data_with: 251,
  Data_variant: 252,
  Data_sharing: 253,
  When_expr: 254,
  Rec_expr: 255,
  Assign_expr: 256,
  Check_test: 257,
  Check_op: 258,
  Check_op_postfix: 259,
  Check_expr: 260,
  Contract_stmt: 261,
  Noparen_arrow_ann: 262,
  Provide_types_stmt: 263,
  Provide_block: 264,
  Provide_spec: 265,
  Provide_name_spec: 266,
  Name_spec: 267,
  Hiding_spec: 268,
  Module_ref: 269,
  Provide_type_spec: 270,
  Provide_data_spec: 271,
  Data_name_spec: 272,
  Provide_module_spec: 273,
  Import_stmt: 274,
  Include_spec: 275,
  Include_name_spec: 276,
  Include_type_spec: 277,
  Include_data_spec: 278,
  Include_module_spec: 279
}
  return module.exports;
})();

var baseParserMod = (function(require) {
  var module = { exports: {} };
  var exports = module.exports;

const {LRParser} = require("@lezer/lr")
const {pyretTokens} = require("./tokens")
exports.parser = LRParser.deserialize({
  version: 14,
  states: "#6lOhQROOO$lQQO'#FRO'dQQO'#FWO'zQQO'#H}O(kQQO'#IOOOQQ'#FV'#FVO(rQQO'#IYO(zQQO'#IYOOQQ'#Ia'#IaO)PQRO'#FQO)PQRO'#FQO.|QROOO(uQQO,5;mO1vQQO'#FiO1}QQO'#FYO2SQQO'#FkO2XQQO'#FoOOQQ'#Fq'#FqOOQQ'#Fr'#FrOOQQ'#Fs'#FsOOQQ'#Ft'#FtOOQQ'#Fu'#FuOOQQ'#Fp'#FpO4[QQO'#FzO6sQQO'#GWOOQQ'#Fy'#FyO7QQQO'#FvO7QQQO'#GRO:_QQO'#FmOOQQ'#G`'#G`O2XQQO'#GgO:{QQO'#GiO;TQQO'#GkO2XQQO'#GoO;]QQO'#GqOOQQ'#Gv'#GvO;mQQO'#GuO;rQQO'#GwO;}QQO'#GsO;rQQO'#GxO<]QQO'#GyO<eQQO'#G}O>kQQO'#HQO2XQQO'#HRO2XQQO'#HVO2XQQO'#HWO>pQQO'#HYO2XQQO'#HZO>uQQO'#H[O?QQQO'#HdO?VQQO'#HgOOQQ'#Fn'#FnO?[QQO'#FlO?cQQO'#HkO?hQQO'#HlO2XQQO'#HtO;rQQO'#HuO?mQQO'#HwO@wQQO'#HzO;]QQO'#HzOOQQ'#FX'#FXO@|QQO,5;rOOQQ,5;r,5;rOARQQO,5>jOAWQQO'#F_OOQQ,5>i,5>iOA`QQO'#ITOAtQQO'#ITOAyQQO'#IROBUQQO'#IROOQQ'#IQ'#IQOBaQQO'#IUOBlQQO'#IVOBaQQO'#IXOOQQ'#IP'#IPOOQQ,5>j,5>jOBwQQO,5>jOCPQRO'#FUOOQQ'#FS'#FSOOQQ,5>t,5>tOARQQO,5>tOFbQQO'#FUOFpQQO,5>tOFuQQO,5>tOOQQ-E<_-E<_OFzQRO,5;lO! [QRO'#FiOOQQ'#Ih'#IhO! iQRO'#GPO!'VQRO'#FmO!+_QRO'#HwQOQQOOOOQQ1G1X1G1XO!+fQQO,5<fO2XQQO,5>bO!,SQQO,5;tO!,_QQO,5<VOOQQ'#Fi'#FiO!,dQQO,5<ZO!,iQQO'#GWO!,sQQO,5<fO!-_QQO'#FZO!/QQQO'#FiO!/_QQO,5<gO;rQQO,5<gO!/gQQO'#FwO!/rQQO,5<bO!/zQQO'#GRO!0RQQO'#GYO!0WQQO'#GYO!0]QQO'#GXO!0hQQO,5<rOOQQ,5<r,5<rO!0mQQO'#G]O!0uQQO,5<vO!0zQQO,5<bO!1SQQO,5<mO!1[QQO'#GTOOQQ,5<n,5<nO!1cQQO,5<nO!1jQQO,5<yO2XQQO,5<{O!1rQQO,5<|O!1zQQO,5=^OOQQ'#Hh'#HhO2XQQO'#I{O!4uQQO,5<XO!5cQQO,5=RO!5kQQO,5=TO!1zQQO,5=VO!6UQQO,5=ZO!6]QQO'#GPO!6|QQO,5=]O2XQQO,5=aO!7RQQO'#FzO;rQQO'#F{O!7mQQO,5=cOOQQ'#Gt'#GtO!7rQQO,5=_O!7}QQO,5=dO!,SQQO'#G{O!8YQQO'#G|OOQQ'#Gz'#GzO!8_QQO,5=eOOQQ'#HO'#HOO2XQQO,5=iO!8jQQO,5=lO!8rQQO,5=mO!9PQQO,5=qO!9^QQO,5=rO!9hQQO,5=tO!9mQQO,5=uO!9zQQO'#H_O!:`QQO'#H]OOQQ'#Iw'#IwO!:qQQO'#H]O!:vQQO,5=vO!;OQQO,5>OO!;^QQO,5>RO!;fQQO,5<WO!;nQQO,5<WO7QQQO,5>VO!;sQQO,5>WO!<OQQO,5>`O!<WQQO,5>aOOQQ'#Hx'#HxOOQQ'#Hy'#HyO!<]QQO,5>cO!<dQQO,5>cO!<lQQO,5>fO!<qQQO,5>fOOQQ1G1^1G1^O!<vQQO1G4UO!<{QQO'#FaO!=QQQO'#F`O!=YQQO,5;yOOQQ,5?l,5?lO!=_QQO,5>oOOQQ-E=O-E=OO!=sQQO'#ISOOQQ,5>m,5>mO!={QQO,5>mOOQQ,5>p,5>pOOQQ'#IW'#IWO!>QQQO,5>qOOQQ,5>s,5>sO!>]QQO1G4UO!>dQQO1G4UOOQQ1G4U1G4UO!>lQQO,5;oO!>qQQO1G4`O!>vQQO'#IbO!>{QQO,5;vO!?ZQQO1G4`O(uQQO1G4`OOQQ-E<f-E<fO!DcQRO,5<XO!GfQRO,5>cO!J{QQO'#F^O!LRQQO'#F_O!LxQQO'#FbO#!XQQO'#F]O##_QQO1G2QOOQQ'#F]'#F]O##yQQO1G4ROOQQ1G3|1G3|O#$QQQO1G1`O#$VQQO1G1qOOQQ1G1u1G1uO!-dQQO'#FiO!1zQQO1G2QO#$[QQO'#F[O#$gQQO,5;uO!1zQQO,5<fO#$oQQO1G2RO#$}QQO1G2RO#%iQQO1G2ROOQQ-E<d-E<dO#%qQQO'#FxO#&PQQO'#F}O#&_QQO,5<cO#)lQQO1G1|OOQQ'#GZ'#GZO7QQQO,5<tO2XQQO,5<tO#)sQQO,5<tO#){QQO,5<sO#*^QQO,5<sOOQQ1G2^1G2^O#*iQQO,5<wO#*pQQO,5<wOOQQ1G2b1G2bO#*xQQO1G1|O#*xQQO1G2XO#+PQQO'#GVOOQQ'#GU'#GUO#+XQQO,5<oOOQQ1G2Y1G2YO#+^QQO1G2YO#+cQQO1G2dOOQQ1G2e1G2eO#+nQQO1G2gOOQQ1G2h1G2hO!;^QQO1G2iO#+sQQO1G2xO#,RQQO,5?gOOQQ-E<y-E<yO#/YQQO1G2mO#/pQQO1G2oOOQQ'#In'#InO#/wQQO1G2oOOQQ1G2o1G2oO#0PQQO1G2qO#2[QQO1G2uOOQQ1G2w1G2wOOQQ1G2{1G2{O2XQQO1G2}O;}QQO'#IrO#2fQQO1G2yO;]QQO1G2yO;rQQO'#IsO#2qQQO1G3OO;]QQO1G3OO#2|QQO,5=gO#3RQQO,5=hO<]QQO'#ItO#3WQQO1G3PO;]QQO1G3PO#3cQQO1G3TO#3hQQO1G3WO2XQQO1G3WO!0WQQO1G3XO;rQQO1G3XO2XQQO1G3]O;rQQO1G3]O#3pQQO1G3^O2XQQO1G3`O#3uQQO1G3aO;rQQO1G3aO!1zQQO,5=yOOQQ,5=x,5=xO#4QQQO,5=wOOQQ-E<u-E<uO#4cQQO'#HaO#4mQQO'#IxO#4uQQO'#H`O#4zQQO1G3bO#5PQQO1G3jO#5[QQO'#GeO!0WQQO'#GeO#5aQQO'#GdO#5uQQO1G3mO#5zQQO'#FiOOQQ'#Hj'#HjO#6VQQO'#HiOOQQ1G1r1G1rO#6_QQO1G1rO#6dQQO1G1rO#6lQQO1G3qO#6tQQO1G3rO;]QQO1G3zO2XQQO1G3{O#6yQQO1G3}O#7RQQO1G3}O2XQQO1G3}O;]QQO1G4QOOQQ1G4Q1G4QO#7ZQQO7+)pO!1zQQO,5;{O#7bQQO,5;zO#7jQQO,5;zOOQQ1G1e1G1eP#7rQQO'#JQO#7wQQO,5>nOOQQ1G4X1G4XOOQQ1G4]1G4]OOQQ,5?m,5?mOOQQ7+)p7+)pO#7ZQQO7+)pOOQQ-E=P-E=PO#8PQQO1G1ZO#8mQQO7+)zOOQQ,5>|,5>|OOQQ-E<`-E<`OOQQ7+)z7+)zO#8tQRO,5?gO#@{QRO1G3}O#AVQQO,5<RO#AmQQO'#F^O#AzQQO,5<UO#BVQQO'#FdOOQQ'#Fc'#FcO#BhQQO'#FcO!1zQQO,5;|O#B|QQO,5;|O!1zQQO,5<QO#CRQQO,5<SO#F`QQO7+)mO!1zQQO'#H|O#FvQQO'#H|OOQQ7+)m7+)mO!1zQQO7+&zOOQQ7+']7+']O#F{QQO7+'lOOQQ1G1a1G1aO#GgQQO7+'mO;uQQO7+'mO#HRQQO7+'mP#HaQQO'#IfOOQQ,5<d,5<dO#HfQQO,5<dOOQQ,5<i,5<iO#HnQQO,5<iO!1zQQO'#F|OOQQ1G1}1G1}O#HvQQO'#GOO#H{QQO7+'hO#I`QQO1G2`OOQQ1G2`1G2`O2XQQO1G2`O!1zQQO1G2`O!0WQQO'#GYOOQQ,5?U,5?UO#IhQQO1G2_OOQQ-E<h-E<hOOQQ,5?V,5?VO#IyQQO1G2cOOQQ-E<i-E<iO#JQQQO7+'hO#JQQQO7+'sO2XQQO'#IiO#JeQQO,5<qOOQQ1G2Z1G2ZO2XQQO7+'tO#JmQQO7+(OO#JrQQO7+(WOOQQ7+(R7+(RO#JwQQO7+(TO!1zQQO'#IdO#J|QQO7+(dOOQQ7+(d7+(dO#KXQQO7+(XO#KdQQO,5=UO;]QQO7+(ZO#KiQQO7+(ZOOQQ-E<l-E<lOOQQ7+(Z7+(ZO2XQQO7+(]O#MTQQO'#FiO#MeQQO'#GpO#&_QQO7+(aO#MjQQO7+(aOOQQ7+(i7+(iOOQQ,5?^,5?^OOQQ-E<p-E<pO;]QQO7+(eO#MrQQO7+(eOOQQ,5?_,5?_OOQQ-E<q-E<qO;]QQO7+(jO#MwQQO7+(jO!1zQQO1G3RO#M|QQO1G3SOOQQ,5?`,5?`OOQQ-E<r-E<rO;]QQO7+(kO#NRQQO7+(kO#NWQQO7+(oO2XQQO7+(rO#N_QQO7+(rO#NiQQO'#HUO#NqQQO'#HSOOQQ'#Iu'#IuO!0WQQO'#HSO#NyQQO7+(sO$ OQQO7+(sO$ WQQO7+(wO$ ]QQO7+(wO$ eQQO'#HXO$ mQQO7+(xO$ uQQO7+(zO$!PQQO7+({O$!UQQO7+({O$!^QQO1G3eP$!rQQO'#H^O$!wQQO'#HbOOQQ'#Iy'#IyO2XQQO'#HbOOQQ,5={,5={O$#SQQO,5=zOOQQ-E<v-E<vOOQQ7+(|7+(|O2XQQO'#HfO$#[QQO'#HfO$#aQQO'#IzO#5SQQO'#HeOOQQ7+)U7+)UO$#lQQO7+)UO2XQQO,5=PO7QQQO,5=PO$$SQQO,5=OO$$^QQO,5=OOOQQ7+)X7+)XO2XQQO,5>UO!;iQQO'#I|O$$eQQO,5>TOOQQ7+'^7+'^O$$mQQO7+'^O#*xQQO7+)]O$$rQQO7+)^O$%TQQO7+)fOOQQ7+)g7+)gO2XQQO7+)iO2XQQO7+)iOOQQ7+)i7+)iO$%YQQO7+)lOOQQ<<M[<<M[O$%_QQO<<M[O$%gQQO1G1gOOQQ,5>},5>}O$%uQQO1G1fOOQQ-E<a-E<aO$%}QQO1G4YO$&VQQO1G4YOOQQ1G4Y1G4YP(VQQO'#JRO$&[QQO'#I`O$&aQQO7+&uOOQQ7+&u7+&uOOQQ'#I['#I[OBaQQO'#I]OBlQQO'#I^OBaQQO'#I_OOQQ'#IZ'#IZOOQQ<<Mf<<MfO$&iQQO<<MfO$&qQRO'#F^O$&xQRO7+)mO$'PQRO'#F]OOQQ1G1m1G1mO$'WQQO1G1pO$'_QQO1G1pOOQQ1G1p1G1pO$'gQQO,5<OO$'uQQO'#FeO$'}QQO,5;}O$(SQQO1G1hO!1zQQO1G1hO$([QQO1G1lO$(dQQO1G1nO$+hQQO,5>hO!1zQQO,5>hO$.}QQO<<JfO;uQQO<<KXOOQQ<<KX<<KXO$/eQQO<<KXPOQQ,5?Q,5?QO;rQQO'#IgO$0PQQO1G2OOOQQ1G2O1G2OO$0XQQO1G2TOOQQ1G2T1G2TO$0aQQO,5<hOOQQ,5<j,5<jO$0lQQO<<KSO#*xQQO7+'zOOQQ7+'z7+'zO$0tQQO7+'zP#3uQQO'#IjP2XQQO'#IkO$0|QQO<<KSO$0|QQO<<K_OOQQ,5?T,5?TOOQQ-E<g-E<gO$1UQQO<<K`OOQQ<<Kj<<KjOOQQ<<Kr<<KrOOQQ<<Ko<<KoO$1^QQO,5?OOOQQ-E<b-E<bOOQQ<<LO<<LOO2XQQO'#GhOOQQ'#Im'#ImO$1oQQO<<KsOOQQ<<Ks<<KsO;]QQO<<KsO$1zQQO1G2pO$2_QQO<<KuO;]QQO<<KuP2XQQO'#GjO$2dQQO<<KwO2XQQO,5=[O$2lQQO<<K{O;rQQO'#IqO$2tQQO<<K{O#&_QQO<<K{O$2|QQO<<LPOOQQ<<LP<<LPO$3RQQO<<LUOOQQ<<LU<<LUO$3WQQO7+(mOOQQ7+(n7+(nO$3fQQO<<LVOOQQ<<LV<<LVO$3kQQO'#HPO$3sQQO<<LZO$3xQQO<<L^OOQQ<<L^<<L^O2XQQO,5=pO!1zQQO,5=pO$4SQQO,5=oO$4[QQO,5=nOOQQ-E<s-E<sOOQQ<<L_<<L_O$4dQQO<<L_O!0WQQO<<L_OOQQ<<Lc<<LcO$4lQQO<<LcO2XQQO<<LcOOQQ,5=s,5=sO#3pQQO'#IvO$4tQQO<<LdOOQQ<<Ld<<LdOOQQ<<Lf<<LfOOQQ<<Lg<<LgO$4|QQO<<LgO#3uQQO<<LgOOQQ,5=},5=}O$5UQQO,5=|OOQQ-E<w-E<wPOQQ'#Ix'#IxO$5aQQO,5>QO$5qQQO,5>QO$5vQQO,5>POOQQ-E<x-E<xOOQQ<<Lp<<LpOOQQ1G2k1G2kO$6RQQO1G2kOOQQ,5?W,5?WO$6ZQQO1G2jOOQQ-E<j-E<jOOQQ1G3p1G3pOOQQ,5?h,5?hOOQQ-E<z-E<zOOQQ<<Jx<<JxO#JQQQO<<LwO$6rQQO'#HnO$6uQQO'#HmO$7WQQO'#HrOOQQ'#JO'#JOO$7]QQO<<LxO!;^QQO'#HsO$0|QQO<<LxO$7]QQO<<LxOOQQ<<MQ<<MQOOQQ<<MT<<MTO$7kQQO<<MTOOQQ<<MW<<MWO$7pQQOANBvO$7wQQOANBvOOQQANBvANBvO$8PQQO'#IcOOQQ,5?k,5?kOOQQ7+)t7+)tO$8UQQO7+)tOOQQ-E<}-E<}OOQQ,5>z,5>zOOQQ-E<^-E<^OOQQ<<Ja<<JaOOQQ,5>w,5>wO$8^QQO,5>xOOQQ,5>y,5>yO$8iQQOANCQO$8pQQOANCQOOQQANCQANCQO$8xQRO,5>hO$9PQRO<<JfO$9WQQO,5?POOQQ7+'[7+'[O$9cQQO7+'[OOQQ-E<c-E<cO$9jQQO,5<POOQQ1G1i1G1iOOQQ7+'S7+'SO$9rQQO7+'SOOQQ7+'W7+'WO$9zQQO7+'YO$=OQQO1G4SOOQQAN@sAN@sO;uQQOAN@sOOQQ,5?R,5?ROOQQ-E<e-E<eOOQQ7+'j7+'jOOQQ7+'o7+'oO$=fQQO'#GQO$=yQQOAN@nO#JQQQO<<KfO2XQQO<<KfO$>OQQOAN@nO$>TQQOAN@yO$>YQQOAN@zOOQQAN@zAN@zO$>bQQO,5=SOOQQ-E<k-E<kOOQQANA_ANA_O;]QQOANA_O$>gQQOANA_OOQQ7+([7+([OOQQANAaANAaO$>lQQOANAaO$>qQQOANAcOOQQ1G2v1G2vO;]QQOANAgOOQQ,5?],5?]OOQQ-E<o-E<oO#&_QQOANAgO$>yQQOANAgOOQQANAkANAkOOQQANApANApOOQQANAqANAqO$?RQQO,5=kO$?YQQO,5=kOOQQANAuANAuOOQQANAxANAxO$?bQQO1G3[OOQQ1G3[1G3[O$@qQQO1G3[O$@yQQO1G3YP$ARQQO'#HTO!0WQQOANAyO$AWQQOANAyO2XQQOANA}O$A]QQOANA}OOQQ,5?b,5?bOOQQ-E<t-E<tOOQQANBOANBOO#3uQQOANBRO$AbQQOANBRP$AgQQO'#HcO2XQQO1G3lPOQQ'#Iz'#IzO#*xQQO7+(VP!;^QQO'#IlO$0|QQOANBcO$AlQQO'#HoOOQQ,5>Y,5>YO!;^QQO'#HqOOQQ,5>X,5>XO$6rQQO,5>^O$6uQQO,5>^OOQQ-E<|-E<|O$0|QQOANBdOOQQ,5>_,5>_O$A}QQOANBdO$7]QQOANBdO2XQQOANBoOOQQG28bG28bO$BSQQOG28bOOQQ<<M`<<M`P$BZQQO'#JPOOQQ1G4d1G4dOOQQ,5?n,5?nOOQQG28lG28lO$B`QQOG28lOOQQ-E=Q-E=QO$BgQRO1G4SOOQQ<<Jv<<JvP!1zQQO'#IeOOQQ<<Jn<<JnOOQQ<<Jt<<JtOOQQG26_G26_OOQQ,5<l,5<lOOQQG26YG26YO$0|QQOANAQOOQQANAQANAQOOQQG26eG26eOOQQG26fG26fO#/YQQO1G2nO$BnQQOG26yOOQQG26yG26yOOQQG26{G26{O$BsQQOG26}OOQQ'#Io'#IoO$B{QQOG26}OOQQG26}G26}O$CTQQOG27RO$CYQQOG27RO;]QQOG27RO$CbQQO1G3VO$CiQQO7+(vO2XQQO7+(vPOQQ,5=o,5=oO$CnQQOG27eOOQQG27eG27eO$CsQQOG27iOOQQG27iG27iO$CxQQOG27mOOQQG27mG27mO$C}QQO7+)WO#JQQQO<<KqO$D_QQOG27}OOQQ'#Hp'#HpO;rQQO'#HpOOQQ,5>Z,5>ZO$DdQQO,5>ZOOQQ,5>],5>]OOQQ1G3x1G3xO$DlQQOG28OOOQQG28OG28OO$0|QQOG28OO$DqQQOG28ZOOQQLD-|LD-|OOQQLD.WLD.WP#8XQQO'#JSO$GuQROG28ZO$HPQQOG26lOOQQ7+(Y7+(YOOQQLD,eLD,eO$HUQQO,5=WO$H^QQOLD,iO$HcQQOLD,iOOQQ-E<m-E<mOOQQLD,iLD,iOOQQLD,mLD,mO;]QQOLD,mO$HkQQOLD,mOOQQ<<Lb<<LbO$HpQQO<<LbOOQQLD-PLD-POOQQLD-TLD-TOOQQLD-XLD-XO$0|QQOANA]OOQQLD-iLD-iOOQQ,5>[,5>[O$JPQQO'#I}O$J_QQO1G3uOOQQ1G3u1G3uOOQQLD-jLD-jO$JgQQOLD-jO2XQQOLD-uOOQQLD,WLD,WO$JlQQO'#GmO$1zQQO1G2rO$J}QQO1G2rO;]QQO!$(!TO$KSQQO!$(!TP$BvQQO'#GlO$KXQQO!$(!XOOQQ!$(!X!$(!XO$K^QQOANA|O$KcQQOG26wOOQQ,5?i,5?iOOQQ-E<{-E<{OOQQ7+)a7+)aOOQQ!$(#U!$(#UOOQQ!$(#a!$(#aOOQQ'#Gn'#GnO;rQQO'#GnOOQQ,5=X,5=XO$KhQQO,5=XOOQQ7+(^7+(^O$1zQQO7+(^O$KpQQO!)9EoO;]QQO!)9EoOOQQ!)9Es!)9EsOOQQG27hG27hOOQQLD,cLD,cOOQQ,5=Y,5=YO$KuQQO'#IpO$LTQQO1G2sOOQQ1G2s1G2sOOQQ<<Kx<<KxOOQQ!.K;Z!.K;ZO$L]QQO!.K;ZOOQQ,5?[,5?[OOQQ-E<n-E<nOOQQ7+(_7+(_OOQQ!4/0u!4/0uO$LbQQO'#FmO2XQQO,5>bO2XQQO,5>bO2XQQO'#I{O2XQQO,5=aO2XQQO,5=aO$LxQQO,5>cO$MPQQO,5>cO$MWQQO1G4RO$MlQQO,5?gO2XQQO1G2}O2XQQO1G2}O2XQQO1G3{O2XQQO1G3{O2XQQO1G3}O2XQQO1G3}O%%WQQO'#H|O%%WQQO7+&zO2XQQO7+)iO2XQQO7+)iO%%WQQO,5>hO2XQQOANBoO2XQQOANBoO2XQQOLD-uO2XQQOLD-uO%%iQQO'#FiO%&VQQO'#GuO%&[QQO'#GuO%&aQQO'#HwO!+fQQO,5<fO2XQQO'#I{O%&wQQO,5<XO%'_QQO,5=cO%'dQQO,5=cO%'iQQO,5>aO%'nQQO,5>aO%'sQQO,5>cO%(^QQO1G1`O%(cQQO1G3}O%(|QQO'#H|O%)RQQO<<MTO%)WQQO<<MTO%)]QQOG28ZO;rQQO'#GwO;rQQO'#GwO;rQQO'#HuO;rQQO'#HuO!,SQQO,5;tO2XQQO7+)iO2XQQO7+)iO%)vQQO'#FYO%){QQO1G3}O%*TQQO1G3}",
  stateData: "%*]~O#rOS~OxVOyUO!nQO!oSO!pRO~O#lPOS#tPW#tPY#tPZ#tP[#tPb#tPf#tPn#tPo#tPp#tPq#tPs#tPw#tP!U#tP!X#tP!Y#tP![#tP!]#tP!^#tP!`#tP!b#tP!d#tP!e#tP!i#tP!k#tP!w#tP!z#tP!{#tP!}#tP#U#tP#Z#tP#]#tP#^#tP#_#tP#`#tP#a#tP#b#tP#c#tP#d#tP#i#tP#j#tP#k#tP#n#tP#o#tP'w#tP~PVO!b[O~OSoOWrOYpOZ![O[!]Ob!WOfmOn![Oo!]OpdOqqOs!VOwnO!UjO!XhO!YyO![vO!]wO!^!RO!`kO!d_O!eaO!i`O!k`O!wbO!z!SO!}cO#UgO#Z!UO#]eO#^!QO#_{O#`!OO#a|O#b}O#czO#d!PO#idO#j^O#kxO#o!XO~Or!aO!b]O!{!YO#[!`O#h!`O#nuO~P$qO!X!bO#[!cO#h!cO~Ob!jO!a!kO!b!dO#[!fO#h!fO#j!iO~Oj!mO~P(VOr!rO!b!oO~O!b!sO~OS#tXW#tXY#tXZ#tX[#tXb#tXf#tXn#tXo#tXp#tXq#tXs#tXw#tX!U#tX!X#tX!Y#tX![#tX!]#tX!^#tX!`#tX!b#tX!d#tX!e#tX!i#tX!k#tX!w#tX!z#tX!{#tX!}#tX#U#tX#Z#tX#]#tX#^#tX#_#tX#`#tX#a#tX#b#tX#c#tX#d#tX#i#tX#j#tX#k#tX#n#tX#o#tX'w#tX~PVOSoOWrOYpOZ![O[!]Ob!WOfmOn![Oo!]OpdOqqOs!VOwnO!UjO!XhO!YyO![vO!]wO!^!RO!`kO!b!xO!d_O!eaO!i`O!k`O!wbO!z!SO!{3sO!}cO#UgO#Z!UO#]eO#^!QO#_{O#`!OO#a|O#b}O#czO#d!PO#idO#j3xO#kxO#n3qO#o!XO~O'w$sP~P,QO^#POP$]XT$]XX$]Xa$]Xe$]Xj$]Xk$]Xl$nXm$]Xt$]Xu$]Xz$]X{$]X|$]X}$]X!O$]X!P$]X!Q$]X!R$]X!S$]X!T$]X!V$]X!Y$]X!Z$]X!_$]X!c$]X!g$]X!j$]X!k$]X!m$]X!q$]X!r$]X!s$]X!t$]X!u$]X#R$]X#S$]X#W$]X#Y$]X#h$]X~O_#QO~P/TO!b#RO~O!b#SO~OSoOWrOYpOfmOpdOqqOwnO!UjO!X#VO!YyO![vO!]wO!^!RO!`kO!b#TO!eaO!i`O!k`O!wbO!z!SO!}cO#]eO#^!QO#_{O#`!OO#a|O#b}O#czO#d!PO#idO#kxO~O!b#WO~OSoOWrOYpOfmOpdOqqOwnO!UjO!V#XO!YyO![vO!]wO!^!RO!_#XO!`#_O!eaO!i`O!k`O!wbO!x#dO!z!SO!|#aO!}cO#]eO#^!QO#_{O#`!OO#a|O#b}O#czO#d!PO#idO#kxO!i#}P!j#}P!k#}P~O!XhO!b#YO#UgO~P4aO!V#XO!_#XO!i#}P!j#}P!k#}P~OP#pOT#nOX#pOa#pOe#lOk#pOm#pOt#pOu#pO!V#oO!Y#mO!Z#pO!_#pO!c#pO!g#pO!j#iO!k#kO!m#pO#W#pO#Y#pO#h#pOj$aXz$aX{$aX|$aX}$aX!O$aX!P$aX!Q$aX!R$aX!S$aX!T$aX!q$aX!r$aX!s$aX!t$aX!u$aX#R$aX#S$aX!x$aXW$aXV$aX#p$aXU$aX~O#P$aX#T$aX]$aX`$aX!y$aX#e$aX#O$aX#V$aX~P7cOW#tO]#tO~O!j#uO!k#uO~O!b3_O!{3tO#n3rOj$sP~P$qOl#yO~O!X#{O!b#zO#UgO~O!X#{O!b#zO#UgO#nuO~O!b$QO!d$RO~O!W$UOS%rPW%rPY%rPf%rPp%rPq%rPw%rP!U%rP!X%rP!Y%rP![%rP!]%rP!^%rP!`%rP!b%rP!e%rP!i%rP!k%rP!w%rP!z%rP!}%rP#]%rP#^%rP#_%rP#`%rP#a%rP#b%rP#c%rP#d%rP#i%rP#k%rP~O!b$WO~O!b$[O~O!b$^Oj&PP#O&PP~O]$cO~O]$dO~O]$eO~P2XO!b$gO~O!b$hO~Oz$kO{$kO|$kO}$kO!O$kO!P$kO!Q$kO!R$kO!S$kO!T$kO!q$kO!r$lO!s$kO!t$kO!u$kO#R$kO#S$kOj&kX~O#]$oO~Oj$qO~O!b!dO~O!b$sO!x$SP~Oe$vOQ&wX`&wXj&wX]&wXv&wX~O!b$wO~Ov$yO`&uXj&uX~OQ${O`&uXj&uX~O!b!dO#[!fO#h!fO~O!b!dO#[$}O#h$}O~O`%QOj%SO~O!j%TOS#xXW#xXY#xXZ#xX[#xXb#xXf#xXn#xXo#xXp#xXq#xXs#xXw#xXx#xXy#xX!U#xX!X#xX!Y#xX![#xX!]#xX!^#xX!`#xX!b#xX!d#xX!e#xX!i#xX!k#xX!n#xX!o#xX!p#xX!w#xX!z#xX!{#xX!}#xX#U#xX#Z#xX#]#xX#^#xX#_#xX#`#xX#a#xX#b#xX#c#xX#d#xX#i#xX#j#xX#k#xX#n#xX#o#xX'w#xX~O`%VO!j%TOQ#xXr$OX~OQ%XO~Or%YO~OS#taW#taY#taZ#ta[#tab#taf#tan#tao#tap#taq#tas#taw#ta!U#ta!X#ta!Y#ta![#ta!]#ta!^#ta!`#ta!b#ta!d#ta!e#ta!i#ta!k#ta!w#ta!z#ta!{#ta!}#ta#U#ta#Z#ta#]#ta#^#ta#_#ta#`#ta#a#ta#b#ta#c#ta#d#ta#i#ta#j#ta#k#ta#n#ta#o#ta'w#ta~PVOP$]XS$]XT$]XW$]XX$]XY$]XZ$]X[$]Xa$]Xb$]Xe$]Xf$]Xk$]Xl$nXm$]Xn$]Xo$]Xp$]Xq$]Xs$]Xt$]Xu$]Xw$]Xz$]X{$]X|$]X}$]X!O$]X!P$]X!Q$]X!R$]X!S$]X!T$]X!U$]X!V$]X!X$]X!Y$]X!Z$]X![$]X!]$]X!^$]X!_$]X!`$]X!b$]X!c$]X!d$]X!e$]X!g$]X!i$]X!j$]X!k$]X!m$]X!q$]X!r$]X!s$]X!t$]X!u$]X!w$]X!z$]X!{$]X!}$]X#R$]X#S$]X#U$]X#W$]X#Y$]X#Z$]X#]$]X#^$]X#_$]X#`$]X#a$]X#b$]X#c$]X#d$]X#h$]X#i$]X#j$]X#k$]X#n$]X#o$]X~O^3cO_2uO'w$]X~PI{O'w$sX~P,QOP#pOT#nOX#pOa#pOe#lOk#pOm#pOt#pOu#pO!V#oO!Y#mO!Z#pO!_#pO!c#pO!g#pO!j#iO!k#kO!m#pO#W#pO#Y#pO#h#pOS$aXW$aXY$aXZ$aX[$aXb$aXf$aXn$aXo$aXp$aXq$aXs$aXw$aXz$aX{$aX|$aX}$aX!O$aX!P$aX!Q$aX!R$aX!S$aX!T$aX!U$aX!X$aX!Y$aX![$aX!]$aX!^$aX!`$aX!b$aX!d$aX!e$aX!i$aX!k$aX!q$aX!r$aX!s$aX!t$aX!u$aX!w$aX!z$aX!{$aX!}$aX#R$aX#S$aX#U$aX#Z$aX#]$aX#^$aX#_$aX#`$aX#a$aX#b$aX#c$aX#d$aX#i$aX#j$aX#k$aX#n$aX#o$aXV$aX~O'w$aX~P! pOz$kO{$kO|$kO}$kO!O$kO!P$kO!Q$kO!R$kO!S$kO!T$kO!q$kO!r$lO!s$kO!t$kO!u$kO#R$kO#S$kOS&kXW&kXY&kXZ&kX[&kXb&kXf&kXn&kXo&kXp&kXq&kXs&kXw&kX!U&kX!X&kX!Y&kX![&kX!]&kX!^&kX!`&kX!b&kX!d&kX!e&kX!i&kX!k&kX!w&kX!z&kX!{&kX!}&kX#U&kX#Z&kX#]&kX#^&kX#_&kX#`&kX#a&kX#b&kX#c&kX#d&kX#i&kX#j&kX#k&kX#n&kX#o&kX~O'w&kX~P!'^O!X%_O!b%^O!i%`O!j%`O!k%`O!X#}P!b#}P#g#}P~P7QO!V#XO!_#XOl#}P~OQ%gO~O#P%hO~O!X#VO!b%iO~P4aO^%jOl$na!x$na#T$na`$na#P$nar$na]$na~O!b%kO~OP$]XT$]XX$]X]$}Xa$]Xe$]Xk$]Xm$]Xt$]Xu$]X!V$]X!Y$]X!Z$]X!_$]X!c$]X!g$]X!j$]X!k$]X!m$]X!x$]X#T$]X#W$]X#Y$]X#h$]X~O^%mO!x$nX#T$nX~P!-dO!x%oO#T%nO~O!i%rO!j%rO!k%sO~OW%uO]%uO~O!b%vO~P7QO]%xO~O!b%vO~O`%zO!x${Xj${X~O!x%|O~O#T%}O!x%PX~O!x&PO~OW&QO]&QO~OW&RO]&RO~O#P$xP~P2XO#P&VO~P2XO!X&XO!b&YO~O!X&]O!b&[O~O!X%_O!b%^O!i%`O!j%`O!k%`O~OP#pOX#pOa#pOk#pOm#pOt#pOu#pO!Z#pO!_#pO!c#pO!g#pO!m#pO#W#pO#Y#pO#h#pOj$aaz$aa{$aa|$aa}$aa!O$aa!P$aa!Q$aa!R$aa!S$aa!T$aa!q$aa!r$aa!s$aa!t$aa!u$aa#R$aa#S$aa!x$aaW$aaV$aa#p$aaU$aa~O#P$aa#T$aa]$aa`$aa!y$aa#e$aa#O$aa#V$aa~P!2]OW&aO]&aO~OU&bOj&eO~OT#nOe#lO!V#oO!Y#mO!k#kO~O!j&gO~P!5sO!b3_O!{3tO#n3rOj$sXh$sXi$sX!x$sX#p$sXU$sX~P$qOj&hO~O^%mOl$nX!x$nX#T$nX`$nX#P$nX]$nXr$nX~Ol&jO~OW&mO]&mO`&kO~OW&pO]&pO`&nO~O!b&rO~OW&uO]&uO`&sO~O`%VOr&xO~O]&yO!j#iO#m&zO~P!5sO]&{O!j#iO#m&|O~P!5sO]&}O!j#iO~P!5sOr'OO~O]'PO!j#iO#m'QO~P!5sO^'RO`&RXj&RX#O&RX#Q&RX#X&RX~O`'SOj&PX#O&PX#Q&PX#X&PX~O!b$^O~O#O'VOj&SP~O!b$^Oj&PP#Q&PP#X&PP~O!`']O!b%vO~Oj'cO!b'`O~O]'eO~O!V#XO!_#XO]#}P~OW'hO]'hO~Ol'iO~O!l'kO~P2XOV'lOj&ka~O]'mO~Oj'nO~O]'oO~O^'pO~O`'qO!x$SX~O!x'sO~Oe$vOQ&wa`&waj&wa]&wav&wa~O!j'uO!k'uO~O!b'vO~Ov$yO`&yaj&ya~Oj'yO~P(VO`'zOj'yO~O#]'|O~O]'}O~O!b(OO~O`%VOr$Oau$Oa!v$Oa~O!b(QO~OP#pOX#pOa#pOk#pOm#pOt#pOu#pO!Z#pO!_#pO!c#pO!g#pO!m#pO#W#pO#Y#pO#h#pOS$aaW$aaY$aaZ$aa[$aab$aaf$aan$aao$aap$aaq$aas$aaw$aaz$aa{$aa|$aa}$aa!O$aa!P$aa!Q$aa!R$aa!S$aa!T$aa!U$aa!X$aa!Y$aa![$aa!]$aa!^$aa!`$aa!b$aa!d$aa!e$aa!i$aa!k$aa!q$aa!r$aa!s$aa!t$aa!u$aa!w$aa!z$aa!{$aa!}$aa#R$aa#S$aa#U$aa#Z$aa#]$aa#^$aa#_$aa#`$aa#a$aa#b$aa#c$aa#d$aa#i$aa#j$aa#k$aa#n$aa#o$aaV$aa~O'w$aa~P!?`OS&kaW&kaY&kaZ&ka[&kab&kaf&kan&kao&kap&kaq&kas&kaw&ka!U&ka!X&ka!Y&ka![&ka!]&ka!^&ka!`&ka!b&ka!d&ka!e&ka!i&ka!k&ka!w&ka!z&ka!{&ka!}&ka#U&ka#Z&ka#]&ka#^&ka#_&ka#`&ka#a&ka#b&ka#c&ka#d&ka#i&ka#j&ka#k&ka#n&ka#o&ka~OV3SO'w&ka~P!DjOe(TO!V$QX!l$QX`$QX#g$QXW$QXS$QXY$QXZ$QX[$QXb$QXf$QXn$QXo$QXp$QXq$QXs$QXw$QX!U$QX!X$QX!Y$QX![$QX!]$QX!^$QX!`$QX!b$QX!d$QX!e$QX!i$QX!k$QX!w$QX!z$QX!{$QX!}$QX#U$QX#Z$QX#]$QX#^$QX#_$QX#`$QX#a$QX#b$QX#c$QX#d$QX#i$QX#j$QX#k$QX#n$QX#o$QX~Ol$QXu$QX!v$QX#P$QXj$QX!x$QX#T$QX#O$QX]$QX#Q$QX#X$QXr$QXh$QXi$QX#p$QXU$QX~P!GpO!X%_O!b(UO!i%`O!j%`O!k%`O!x$SP~O!X%_O!b%^O!i(YO!j(YO!k(YO~O#g(ZO~P!LgO!V(]O!l$PX`$PX#g$PXW$PXS$PXY$PXZ$PX[$PXb$PXf$PXn$PXo$PXp$PXq$PXs$PXw$PX!U$PX!X$PX!Y$PX![$PX!]$PX!^$PX!`$PX!b$PX!d$PX!e$PX!i$PX!k$PX!w$PX!z$PX!{$PX!}$PX#U$PX#Z$PX#]$PX#^$PX#_$PX#`$PX#a$PX#b$PX#c$PX#d$PX#i$PX#j$PX#k$PX#n$PX#o$PX~Ol$PXu$PX!v$PX#P$PX!x$PX#T$PXj$PX#O$PX]$PX#Q$PX#X$PXr$PXh$PXi$PX#p$PXU$PX~P!MPO!l(^Ol$ni!x$ni#T$ni`$ni#P$nir$ni]$ni~O#g(`O~P!LgOl(cO~O!b(dO~O`%VOu$OX!v$OX~Ou(fO!v(fO~O!x(gO!X'Ya!b'Ya#U'Ya~OQ(hOl$oi!x$oi#T$oi`$oi#P$oir$oi]$oi~O!x(gO#T(iO~O!X#{O!b#zO#P(kO#UgO~O!X#{O!b#zO#P(mO#UgO~O#g(oOW$pP]$pP~Od(qOS$rPW$rPY$rPZ$rP[$rPb$rPf$rPn$rPo$rPp$rPq$rPs$rPw$rP!U$rP!X$rP!Y$rP![$rP!]$rP!^$rP!`$rP!b$rP!d$rP!e$rP!i$rP!k$rP!w$rP!z$rP!{$rP!}$rP#U$rP#Z$rP#]$rP#^$rP#_$rP#`$rP#a$rP#b$rP#c$rP#d$rP#i$rP#j$rP#k$rP#n$rP#o$rP#p$rP~O!x$rP~P#&jO](uO^(vO~O!`(wO!b%vO!|#aO!x${aj${a~O`(yO!x${aj${a~O!x%Pa~P2XO#T(|O!x%Pa~Oj$rP~P#&jO`)QO#P$yX~O#P)SO~O`)TO~O!`']O!b%vO!e)UO~O!y)WO~O`)YOu)[O!l(^O!v)[O~O!j#iOP'oaX'oaa'oaj'oak'oam'oat'oau'oaz'oa{'oa|'oa}'oa!O'oa!P'oa!Q'oa!R'oa!S'oa!T'oa!Z'oa!_'oa!c'oa!g'oa!m'oa!q'oa!r'oa!s'oa!t'oa!u'oa#R'oa#S'oa#W'oa#Y'oa#h'oa#P'oa!x'oa#T'oaW'oa]'oa`'oa!y'oaV'oa#e'oa#O'oa#p'oaU'oa#V'oa~P!5sO!b3_O!{3tO#n3rOh$sPi$sPj$sP~P$qO!h)_O~P2XOU)`Oj)bO~O!l(^O#P)cO~OSoOWrOYpOfmOpdOqqOwnO!UjO!XhO!YyO![vO!]wO!^!RO!`kO!eaO!i`O!k`O!wbO!z!SO!}cO#UgO#]eO#^!QO#_{O#`!OO#a|O#b}O#czO#d!PO#idO#kxO~O!b)dO#P)fO~P#0XOW)kO])kO`&kO~OW)oO])oO`&nO~Ol)qO~OQ)rO~OW)uO])uO`&sO~O])wO~O`%VOr)xO~O!b*SO~O!`(wO!b%vO!|#aO~O`'SOj&Pa#O&Pa#Q&Pa#X&Pa~Oj&UP#O&UP~P2XOj&SX#O'lX~O#O'VO~Oj*aO~Oj*fO#Q*cO#X*bO~O]*hO~O`*jOj%WX!x%WX#p%WXU%WX#V%WX~Oj*lO~O]*mO`$]Xj$]X~O`*nOj&]X~Oj*pO~Oj*pO!b'`O~OW*rO]*rO~O]*sO~OV*vOj&ki~O!j*wO!k*wO~Oj*zO~P(VO!b$sO!x$Sa~O`+OO!x$Sa~Oe$vO~O!b+QO#P+SO~O`+UO#P+WO~Ob+ZO!a+[O!b!dO#[!fO#h!fO#j+YO~Oj+^O~P#8XO!j#iOP'oaS'oaW'oaX'oaY'oaZ'oa['oaa'oab'oaf'oak'oam'oan'oao'oap'oaq'oas'oat'oau'oaw'oaz'oa{'oa|'oa}'oa!O'oa!P'oa!Q'oa!R'oa!S'oa!T'oa!U'oa!X'oa!Y'oa!Z'oa!['oa!]'oa!^'oa!_'oa!`'oa!b'oa!c'oa!d'oa!e'oa!g'oa!i'oa!k'oa!m'oa!q'oa!r'oa!s'oa!t'oa!u'oa!w'oa!z'oa!{'oa!}'oa#R'oa#S'oa#U'oa#W'oa#Y'oa#Z'oa#]'oa#^'oa#_'oa#`'oa#a'oa#b'oa#c'oa#d'oa#h'oa#i'oa#j'oa#k'oa#n'oa#o'oa'w'oaV'oa~P!5sOS&kiW&kiY&kiZ&ki[&kib&kif&kin&kio&kip&kiq&kis&kiw&ki!U&ki!X&ki!Y&ki![&ki!]&ki!^&ki!`&ki!b&ki!d&ki!e&ki!i&ki!k&ki!w&ki!z&ki!{&ki!}&ki#U&ki#Z&ki#]&ki#^&ki#_&ki#`&ki#a&ki#b&ki#c&ki#d&ki#i&ki#j&ki#k&ki#n&ki#o&ki~OV3WO'w&ki~P#>PO!b+cO~Oe(TO!V$QX!l$QX`$QX#g$QX~O^'pO!x$QX#T$QX~P#A[O!l(^O!x+fO#T+dO~O`)YO!l(^O#g$WXu$WX!v$WX~O!X%_O!b(UO!i(YO!j(YO!k(YO#g(ZO~O#g+kO~O!j+mO!k+mO~O`)YO!l(^O#g$WXS&oqW&oqY&oqZ&oq[&oqb&oqf&oqn&oqo&oqp&oqq&oqs&oqw&oq!U&oq!X&oq!Y&oq![&oq!]&oq!^&oq!`&oq!b&oq!d&oq!e&oq!i&oq!k&oq!w&oq!z&oq!{&oq!}&oq#U&oq#Z&oq#]&oq#^&oq#_&oq#`&oq#a&oq#b&oq#c&oq#d&oq#i&oq#j&oq#k&oq#n&oq#o&oq~Oj&oqh&oqi&oq!x&oq#p&oqU&oq~P#CZO#g+oO~O!l(^Ol$nq!x$nq#T$nq`$nq#P$nqr$nq]$nq~OQ+qOl$oq!x$oq#T$oq`$oq#P$oqr$oq]$oq~O!x+sO!X'Ya!b'Ya#U'Ya~O#T+tO~O`+uO#P+wO~O`+uO#P+yO~O#]+{O~O!b3_O!{3tO#n3rO!x$sP#p$sP~P$qOW+}O]+}O~O!`(wO!b%vO!|#aO!x${ij${i~O!x%Pi~P2XO!b3_O!{3tO#n3rOj$sP#p$sP~P$qO`)QO#P$ya~O!x,XO~O!x,YO~O!x,ZO~O`)YOu,^O!v,^O~Oh,cOi,_Oj,bO~O#e,dO~O!h,fO~P2XOP$]XT$]XX$]Xa$]Xe$]Xk$]Xm$]Xt$]Xu$]X!V$]X!Y$]X!Z$]X!_$]X!c$]X!g$]X!j$]X!k$]X!m$]X#W$]X#Y$]X#h$]X~O^%mO`$]Xr$nX#P$]X~P#KpOr,iO~O`,kO#P,mO~Oj,oO~Oj,qO~O!b,sO~Oj,uO~O!y%sP~P2XOj,yO!j#iO~P!5sO],zO^,{O~O`,|Oj%vX~Oj-PO~O]-RO`+uO~Oj-SO~O]-UO`+uO~OR-VOc-VO~O`-WOj-YO~Oj-ZO!j#iO~P!5sOj-[O~O]-^O`+uO~O!l(^O`&Rij&Ri#O&Ri#Q&Ri#X&Ri~O`'SO~O`-_Oj&UX#O&UX~Oj&Sa#O'lX~O!b-dO~Oj&XX#Q'nX#X'nX~Oj-gO~Oj%Wa!x%Wa#p%WaU%Wa#V%Wa~O!`']O!b%vO~P$#qO`-kO~P$#qO`*nOj&]a~Oj-pO~OU-tO!b-rO#V-wOj&gP#p&gP~Oj-zO~Oj-}O~O`.OOj.QO~O!l(^O`$Ti!x$Ti#P$Ti~O!b$sO!x$Si~O`.SO#P.TO~O!b.UO~O#].WO~O`+UO#P.YO~O`.^Oj.`O~O'w$QX~P!GpO'w&oq~P#CZO'w$PX~P!MPO!x.dO~P!1zO!x.dO#T.eO~O`)YO#g$Wau$Wa!v$Wa~O`.RO#P$XX~O#P.hO~O!l(^O#P.iO~Ou.kO!v.kO~O!b#TO~O!l(^OS&paW&paY&paZ&pa[&pab&paf&pan&pao&pap&paq&pas&paw&pa!U&pa!X&pa!Y&pa![&pa!]&pa!^&pa!`&pa!b&pa!d&pa!e&pa!i&pa!k&pa!w&pa!z&pa!{&pa!}&pa#U&pa#Z&pa#]&pa#^&pa#_&pa#`&pa#a&pa#b&pa#c&pa#d&pa#i&pa#j&pa#k&pa#n&pa#o&pa~Oj&pah&pai&pa!x&pa#p&paU&pa~P$(iO!l(^OS#|yW#|yY#|yZ#|y[#|yb#|yf#|yn#|yo#|yp#|yq#|ys#|yw#|y!U#|y!X#|y!Y#|y![#|y!]#|y!^#|y!`#|y!b#|y!d#|y!e#|y!i#|y!k#|y!w#|y!z#|y!{#|y!}#|y#U#|y#Z#|y#]#|y#^#|y#_#|y#`#|y#a#|y#b#|y#c#|y#d#|y#i#|y#j#|y#k#|y#n#|y#o#|y~Oj#|yh#|yi#|y!x#|y#p#|yU#|y~P$,OOQ.oOl$oy!x$oy#T$oy`$oy#P$oyr$oy]$oy~O`+uO#P.rO~O`+uO#P.sO~O!l(^OW$pa]$pa~O#p.tO!x$tP~O].wO!l(^O~O#p.tOj$tP~O`)QO#P.{O~O!l(^O`'Wau'Wa!v'Wa#g'Wa~Oh/POi,_Oj/OO~O!b3_O!{3tO#n3rOU$sPj$sP~P$qOj/SO~OW/UO]/UO~OW/WO]/WO~O`,kO#P/ZO~Oj/]O~Oj/^O~O!l(^OW%oq]%oq`%oq~Oj/_O~O`/`O!y%sX~O!y/bO~Oj/cO!j#iO~P!5sOj%va!b%wa~O`/gOj%va~O]/iO`+uO~O]/kO`+uO~O`-WOj/oO~O]/pO`+uO~O`-_Oj&Ua#O&Ua~O!j#iOj&Ya#Q&Ya#X&Ya~P!5sO#m/sO~Oj&Xa#Q'nX#X'nX~OW/uO]/uO~O!`']O!b%vOj%Wi!x%Wi#p%WiU%Wi#V%Wi~O!j/xO#q/zOU&ePj&eP#V&eP#p&eP~O!b/|O~OU-tO#V-wOj&gP#p&gP~O#P0TO~Oj0UO~P(VO`0VOj0UO~O!b$sO~O`.SO#P0WO~Ov$yO`'Qaj'Qa~Oj0[O~P#8XO`0]Oj0[O~O'w&pa~P$(iO'w#|y~P$,OO!l(^O!x'Xa#T'Xa~O!x0`O~P!1zO`.RO#P$Xa~O!l(^O#P0bO~O#P0cO~O!l(^OS&piW&piY&piZ&pi[&pib&pif&pin&pio&pip&piq&pis&piw&pi!U&pi!X&pi!Y&pi![&pi!]&pi!^&pi!`&pi!b&pi!d&pi!e&pi!i&pi!k&pi!w&pi!z&pi!{&pi!}&pi#U&pi#Z&pi#]&pi#^&pi#_&pi#`&pi#a&pi#b&pi#c&pi#d&pi#i&pi#j&pi#k&pi#n&pi#o&pi~Oj&pih&pii&pi!x&pi#p&piU&pi~P$:PO!b3_O!{3tO#n3rO!x$sPj$sP~P$qO!x0fO~Oj0fO~Oj0iO~O`)QO#P0jO~O]0kO~Oj0mO~Oj0nO~OU0oOj0rO~OW0uO]0uO~O!y%sa~P2XO`0vO!y%sa~OP#pOX#pOa#pOk#pOm#pOt#pOu#pO!Z#pO!_#pO!c#pO!f0wO!g#pO!j#iO!m#pO#W#pO#Y#pO#h#pO`$aXj$aX~P!5sO]0xO!l(^O~Oj%vi!b%wa~O`0yO~Oj0{O~Oj0}O~Oj1PO~O`-_O~O!X#{O!b#zO!|1UO#P1VO#UgO~Oj1[O~Oj1_O~P(VO`.SO~Oj1`O~P#8XO'w&pi~P$:POj1eO~Og1gO!b1fO~OU1hOj1jO~Oj1kO~OW1lO]1lO~O!y%si~P2XO!b1nO~Oj1pO~Oj1qO~Oj1rO~O!j#iOj&Yq#Q&Yq#X&Yq~P!5sOj1tO~O`1vO#P1xO~Oj1yO~OV1{Oj&k!Z~OS&k!ZW&k!ZY&k!ZZ&k!Z[&k!Zb&k!Zf&k!Zn&k!Zo&k!Zp&k!Zq&k!Zs&k!Zw&k!Z!U&k!Z!X&k!Z!Y&k!Z![&k!Z!]&k!Z!^&k!Z!`&k!Z!b&k!Z!d&k!Z!e&k!Z!i&k!Z!k&k!Z!w&k!Z!z&k!Z!{&k!Z!}&k!Z#U&k!Z#Z&k!Z#]&k!Z#^&k!Z#_&k!Z#`&k!Z#a&k!Z#b&k!Z#c&k!Z#d&k!Z#i&k!Z#j&k!Z#k&k!Z#n&k!Z#o&k!Z~OV3]O'w&k!Z~P$DyOj1|O~O!j1}O#f2OO~O#f2QO~Og2RO!b1fO~Oj2UO~OP#pOX#pOa#pOk#pOm#pOt#pOu#pO!Z#pO!_#pO!c#pO!f2VO!g#pO!j#iO!m#pO#W#pO#Y#pO#h#pO`$aXj$aX~P!5sO!X#{O!b#zO!|1UO#UgO~O`1vO#P2ZO~Oj2[O~O!X#{O!b#zO!|2_O#P2`O#UgO~O#f2cO~O#f2eO~Oj2fO~O!b2gO~Oj2hO~O`2jO#P2lO~Oj2nO~O!X#{O!b#zO!|2_O#UgO~O`2jO#P2rO~Oj2sO~Oj$aXh$aXi$aX!x$aX#p$aXU$aX~P! pO!l3yO~P2XO!l3zO~P2XO!X%_O!b+`O!i(YO!j(YO!k(YO#g3UO~O!j#iOP'oaS'oaW'oaX'oaY'oaZ'oa['oaa'oab'oaf'oaj'oak'oam'oan'oao'oap'oaq'oas'oat'oau'oaw'oaz'oa{'oa|'oa}'oa!O'oa!P'oa!Q'oa!R'oa!S'oa!T'oa!U'oa!X'oa!Y'oa!Z'oa!['oa!]'oa!^'oa!_'oa!`'oa!b'oa!c'oa!d'oa!e'oa!g'oa!i'oa!k'oa!m'oa!q'oa!r'oa!s'oa!t'oa!u'oa!w'oa!z'oa!{'oa!}'oa#R'oa#S'oa#U'oa#W'oa#Y'oa#Z'oa#]'oa#^'oa#_'oa#`'oa#a'oa#b'oa#c'oa#d'oa#h'oa#i'oa#j'oa#k'oa#n'oa#o'oah'oai'oaV'oa!x'oa#p'oaU'oa~P!5sO!X%_O!b+`O!i%`O!j%`O!k%`O~O^#PO_2vOj$]Xh$]Xi$]X!x$]X#p$]XU$]X~PI{Ol2xO~Ol2yO~Oj&kXh&kXi&kX!x&kX#p&kXU&kX~P!'^Oj$aah$aai$aa!x$aa#p$aaU$aa~P!?`Ol3OO~Ol3PO~Ol3QO~Ol3RO~OV3TOj&kah&kai&ka!x&ka#p&kaU&ka~P!DjOl3VO~OV3XOj&kih&kii&ki!x&ki#p&kiU&ki~P#>PO#g3YO~O#P3ZO~O#P3[O~OV3^Oj&k!Zh&k!Zi&k!Z!x&k!Z#p&k!ZU&k!Z~P$DyO!b3uO~O!j3vO!k3vO~O!j3wO!k3wO~O",
  goto: "!-U'wPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPPP'x'{(O([([(b(h(n)g*^*z+Q,r-f.Z._-i.k.u/O-i,r-i/R-i)g)g1t6S9a9a;z;z;z;z;z9a>e>y>|@zBgCy>yDVDiFm9a9aGYGnGr9aGvHTHa9aIV9a9a9a9a9a9aIZIj9a9aIv9aIz9aJOJSJV9aJ]9a9a9aJcJiKjL{9a9aMvM|M|9aNQNT9a9aNWNaNg9a9aNo9a9a9aNuN{! Q! X! [! b! e9a! i! l9a! r!!Q!!W)g)g!!_!!b!!h!!l!!r!!z!#Q)g)g)g)g!#[!#e)g)g!#n(h(h!#r!$P!$Y!$u!%O!$P!$P!%k!$P(b!%q!%y!%y!%y!%y!&P!&V!&a!&l!&v!'S!'Y!'a!'w!(q!)P!)V!)]!)c!)i!)o!)u!){!*R!*X!*_!*e!*m!*s!*z!+Q!+W!+^!+n!+t!+z!,U!,[!,t!-ORZORYOQ!qUQ!tVQ#O[R(Q%YX!pUV[%YXWOXY!wXTOXY!wQ!_Q!g!yZr!]!z#w&a&m&p&u'h'm(r)O)P)_)k)o)u,c,d,f-q.t.v/P/W0k0u1R1l2O2Q2c2e!i!^QZr!]!z#w&a&m&p&u'h'm(r)O)P)_)k)o)u,c,d,f-q.t.v/P/W0k0u1R1l2O2Q2c2e`#]hjk#V#_$g%w*iQ%d#PQ%f#RQ&q$QQ'g$hQ2|3cR3k3uQ!uVR%l#XU%b#P%m3cQ&^#oQ&f#uQ(V%_U(W%`(Y(]Q(_%dQ(e%jQ*X'RQ*|'pQ+a2|Q+j(ZQ+n(`Q+p(cQ+z(oQ,P(vQ,[)YQ,r)qQ.a3UQ.b3VU.c+d.e0aQ.j+kQ.m+oQ/f,{R0_3Y!U%a#P#o#u%_%`%d%j%m'R'p(Y(Z(](`(c(o(v)Y)q+d+k+o,{.e0a3cX+b2|3U3V3YQ!cR!_%c#P#o#u%_%`%d%j%m'R'p(Y(Z(](`(c(o(v)Y)q+d+k+o,{.e0a2|3U3V3Y3cT$u!b%_S$t!b%_U*}'q+O.RR+h(YS([%`(YQ(a%dR3m2|W(X%`%d(Y2|R+l(]R+i(Y&O!TQZ`hnqr{|}!P!U!X!]!z#Q#V#i#k#m#q#w#y$V$m%x%}&a&b&g&j&m&p&u&x&{'O'V'h'i'l'm(r(u(|)O)P)Q)T)_)`)c)k)o)u)w)x*]*b*h*m*v*w,R,_,c,d,f,g,i,z-U-q.t.v.w/P/W/`/k/s0T0k0u0v0x1R1l1{2O2Q2c2e2u2v2w2x2y2z2{3O3P3Q3R3S3T3W3X3Z3[3]3^3d3v3wU'a$e'e*nR.l+mQ!ZQS!|Z!zQ#U`S#eh#VQ#snQ$f!UQ$i!XU%e#Q2u2vS&S#i&gQ&W#kQ&Z#mU&i#y2x2yQ&v$VQ'j$mQ(S2zQ(t%xU({%}(|,RU)^&b)`,gU)h&j3O3PQ*Q&{Q*Z'VU*u'i3Q3RU*x'l3S3TQ,O(uU,U)Q/`0vQ,W)TQ,h)cQ,v)wQ-`*]Q-h*hQ-m*mU-{*v3W3XQ-|*wQ.|,_Q/V,iQ/e,zQ/l-UQ0h.wQ0|/kQ1^0TQ1b3ZQ1n0xU2]1{3]3^!b3br!]#w&a&m&p&u'h'm(r)O)P)_)k)o)u,c,d,f-q.t.v/P/W0k0u1R1l2O2Q2c2eQ3l2{Q3n3vQ3o3wR3p3[#SlQ`hn!U!X#Q#V#i#k#m#y$V$m%x%}&b&g&j&{'V'i'l(u(|)Q)T)`)c)w*]*h*m*v*w,R,_,g,i-U.w/`/k0T0v1{3v3wf!{Z!z2u2x2z3O3Q3S3W3Z3]Q#vqQ$X{Q$Y|Q$Z}Q$]!PQ&_#qQ(R2wQ)y&xQ*U'OQ,x)xQ-c*bQ/d,zQ1Q/sQ1o0x!t2tr!]#w&a&m&p&u'h'm(r)O)P)_)k)o)u,c,d,f-q.t.v/P/W0k0u1R1l2O2Q2c2e2v2y2{3P3R3T3X3[3^R2}3d&P!TQZ`hnqr{|}!P!U!X!]!z#Q#V#i#k#m#q#w#y$V$m%x%}&a&b&g&j&m&p&u&x&{'O'V'h'i'l'm(r(u(|)O)P)Q)T)_)`)c)k)o)u)w)x*]*b*h*m*v*w,R,_,c,d,f,g,i,z-U-q.t.v.w/P/W/`/k/s0T0k0u0v0x1R1l1{2O2Q2c2e2u2v2w2x2y2z2{3O3P3Q3R3S3T3W3X3Z3[3]3^3d3v3w&PfQZ`hnqr{|}!P!U!X!]!z#Q#V#i#k#m#q#w#y$V$m%x%}&a&b&g&j&m&p&u&x&{'O'V'h'i'l'm(r(u(|)O)P)Q)T)_)`)c)k)o)u)w)x*]*b*h*m*v*w,R,_,c,d,f,g,i,z-U-q.t.v.w/P/W/`/k/s0T0k0u0v0x1R1l1{2O2Q2c2e2u2v2w2x2y2z2{3O3P3Q3R3S3T3W3X3Z3[3]3^3d3v3wS#^h#VQ#gjS#hk#_Q'f$gQ(s%wR-i*iR%t#]!|sQZruvw!Y!]!z#w&a&k&m&n&p&u'h'm(r)O)P)_)k)o)u,c,d,f-q.t.v/P/W0k0u1R1l2O2Q2c2e3q3r3s3tS#Zh#{Q%p#[Q(l%rQ(n%sS)e&g,kQ*P&zQ*R&|Q*W'QQ.p+uS1T/x1vQ1u1US2^1}2jR2i2_#piQZhruvw!Y!]!z#[#w#{%r%s&a&g&k&m&n&p&u&z&|'Q'h'm(r)O)P)_)k)o)u+u,c,d,f,k-q.t.v/P/W/x0k0u1R1U1l1v1}2O2Q2_2c2e2j3q3r3s3tQ+r(hQ.n+qR0d.o#qiQZhruvw!Y!]!z#[#w#{%r%s&a&g&k&m&n&p&u&z&|'Q'h'm(r)O)P)_)k)o)u+u,c,d,f,k-q.t.v/P/W/x0k0u1R1U1l1v1}2O2Q2_2c2e2j3q3r3s3tQ(p%tQ,j)fQ/[,mR0t/ZQ(r%uQ)O&QQ)P&RQ-q*rQ.v+}R1R/uQ!}ZQ#xrQ$p!]Q)]&aQ)l&mQ)p&pQ)v&uQ*t'hQ*y'mQ+|(rQ,S)OQ,T)PQ,e)_Q,n)kQ,p)oQ,t)uQ/Q,cQ/R,dQ/T,fQ/w-qQ0e.tQ0g.vQ0l/PQ0s/WQ1d0kQ1m0uQ1s1RQ2T1lQ2b2OQ2d2QQ2m2cR2o2eQ.u+|Q.x,SQ.y,TQ0R-xQ1S/wQ1Z0PQ1c0gQ1z1]R2W1su#jl!{#v$X$Y$Z$]&_(R)y*U,x-c/d1Q1o2t2}T&U#i&gT&T#i&gS#ch#VQ*V'PQ/q-^R1O/pY#bh#V'P-^/pV(x%z(y,Q`#`h#V%z'P(y,Q-^/pS%w#_(wQ%y#a`'[$d&X&]*j-k-w/v/zW)z&y)}-R/iR*i']T#fh#VQ'_$dQ)V&XQ)X&]Q0Q-wR1X/zY'^$d&X&]-w/zV-j*j-k/vT,`)],aT&c#t&dT0p/U0qR2P1fQ2a1}R2p2jQ)g&gR/X,kQ$OvR)i&k!h!^QZr!]!z#w&a&m&p&u'h'm(r)O)P)_)k)o)u,c,d,f-q.t.v/P/W0k0u1R1l2O2Q2c2eS#}v&kQ$PwR)m&nYtQvw&k&nQ#|uQ$j!YS3`Z!z!b3ar!]#w&a&m&p&u'h'm(r)O)P)_)k)o)u,c,d,f-q.t.v/P/W0k0u1R1l2O2Q2c2eQ3f3qQ3g3rQ3h3sR3i3t!h!^QZr!]!z#w&a&m&p&u'h'm(r)O)P)_)k)o)u,c,d,f-q.t.v/P/W0k0u1R1l2O2Q2c2eT#}v&kQ$TxR)s&sT$Sx&sR$VyR,w)wQ*O&yQ/j-RR0z/iX)|&y)}-R/iU){&y-R/iR,})}Q*T&}R/m-WQ$b!QR'Z$cV$`!Q$a$cS$_!Q$cR'T$aR'Y$bQ'W$bR*_'XR*^'VT*['V*]R*g'ZQ*d'ZR-e*eW#ql#r/d1oS2w!{%[T3d2t3eQ'd$eR*q'eS'b$e'eR-n*nR-y*sQ-s*sR/}-tT/y-r/|Q1W/xR2X1vS/{-r-sT1Y/|/}X-u*s-v-y0SQ-x*sS0P-v-yR1]0SQ$m!ZQ2z!|R2{3bQ$n!ZQ%]!|R3j3bT(b%d2|Q!nSY'x%Q'z+T.O0VR*{'o_!lS%Q'o'z+T.O0V^!hS%Q'o'z+T.O0VQ$|!iQ%P!kW+X'}.^0]1aQ.Z+YR.]+[Q$z!fQ'w%OR0Y.[n!gS!i!k%Q'o'z'}+T+Y+[.O.^0V0]1aQ$r!aS$}!j+ZR%U!rQ%O!jR.[+ZQ+_'}V0Z.^0]1aX+]'}.^0]1aQ+V'|R.X+VQXOS!vX!wR!wYS%W!s%kQ&w$WT(P%W&wQ'r$tS+P'r.gR.g+hQ)Z&^U+g(W(_+aT,])Z+gQ+e(VR.f+eS#[h#{R%q#[Q+v(lQ+x(nQ-Q*PQ-T*RQ-]*WZ.q+v+x-Q-T-]Q!zZ!`#wr!]&a&m&p&u'h'm(r)O)P)_)k)o)u,c,d,f-q.t.v/P/W0k0u1R1l2O2Q2c2eT%Z!z#wQ)R&SU,V)R.z/aQ.z,WR/a,vQ%{#bR(z%{Q&O#eR(}&OQ*k'^R-l*kQ,a)]R.},aQ&d#tR)a&dQ0q/UR1i0qQ2k2aR2q2kQ,l)gR/Y,lQ&l$OR)j&lQ&o$PR)n&oQ&t$TR)t&tU)}&y-R/iR-O)}Q-X*TR/n-XS$a!Q$cR'U$aQ'X$bR*`'XQ*]'VR-a*]Q*e'ZR-f*eU#rl/d1oQ%[!{U&`#r%[3eR3e2tQ*o'bR-o*oQ1w1WR2Y1wQ-v*sS0O-v0SR0S-yQ+R'uR.V+Rv!eS!a!i!j!k!r%Q'o'z'}+T+Y+Z+[.O.^0V0]1aR$x!eQ%R!nS'{%R.PR.P*{Q._+_R0^._",
  nodeNames: "⚠ AND AS ASCENDING ASK BANG BAR BECAUSE BLOCK CARET CASES CHECK CHECKCOLON COLON COLONCOLON COLONEQUALS COMMA DASH DATA DESCENDING DOC DOT DOTDOTDOT ELSE ELSECOLON ELSEIF END EQUALEQUAL EQUALS EQUALTILDE EXAMPLES EXAMPLESCOLON FALSE FOR FROM FUN GEQ GT HIDING IF IMPORT INCLUDE IS ISEQUALEQUAL ISEQUALTILDE ISNOT ISNOTEQUALEQUAL ISNOTEQUALTILDE ISNOTROUGHLY ISNOTSPACESHIP ISROUGHLY ISSPACESHIP LAM LANGLE LAZY LBRACE LBRACK LEQ LET LETREC LOAD_TABLE LT METHOD MODULE NAME NEQ NEWTYPE NUMBER OF OR OTHERWISECOLON PARENAFTERBRACE PARENNOSPACE PARENSPACE PERCENT PLUS PROVIDE PROVIDECOLON PROVIDE_TYPES RAISES RAISESNOT RAISESOTHER RAISESSATISFIES RAISESVIOLATES RANGLE RATIONAL RBRACE RBRACK REACTOR REC REF ROUGHRATIONAL ROW RPAREN SANITIZE SATISFIES SATISFIESNOT SEMI SHADOW SHARING SLASH SOURCECOLON SPACESHIP SPY STAR STRING TABLE TABLE_EXTEND TABLE_EXTRACT TABLE_FILTER TABLE_ORDER TABLE_SELECT TABLE_UPDATE THENCOLON THICKARROW THINARROW TIMES TRUE TYPE TYPE_LET USE USING VAR WHEN WHERE WITH Space Program Prelude Use_stmt Import_source Import_special Import_name Provide_stmt Provide_vals_stmt Stmt Type_expr Ty_params Comma_names Ann Name_ann Record_ann Trailing_opt_comma_ann_field Ann_field Arrow_ann Arrow_ann_args Comma_anns Comma_ann_field App_ann Dot_ann Pred_ann Id_expr Tuple_ann Newtype_expr Spy_stmt Binop_expr Expr Paren_expr Prim_expr Num_expr Frac_expr Rfrac_expr Bool_expr String_expr Lambda_expr Fun_header Args Binding Name_binding Tuple_binding Return_ann Bad_args Doc_string Block Where_clause Method_expr App_expr App_args Opt_comma_binops Comma_binops Obj_expr Obj_fields Obj_field Key Tuple_expr Tuple_fields Tuple_get Dot_expr Template_expr Bracket_expr Get_bang_expr Update_expr Fields Field Extend_expr If_expr Else_if If_pipe_expr If_pipe_branch Cases_expr Cases_branch Cases_args Cases_binding For_expr For_bind User_block_expr Inst_expr Multi_let_expr Let_binding Let_expr Toplevel_binding Var_expr Letrec_expr Type_let_expr Type_let_bind Type_bind Newtype_bind Construct_expr Construct_modifier Trailing_opt_comma_binops Table_select Table_extend Table_extend_fields List_table_extend_field Table_extend_field Table_filter Table_order Column_order Table_extract Table_update Table_expr Table_headers List_table_header Table_header Table_rows Table_row Table_items List_table_item Load_table_expr Load_table_specs Load_table_spec Reactor_expr Binop Spy_contents Spy_field Fun_expr Data_expr First_data_variant Variant_constructor Variant_members Variant_member Data_with Data_variant Data_sharing When_expr Rec_expr Assign_expr Check_test Check_op Check_op_postfix Check_expr Contract_stmt Noparen_arrow_ann Provide_types_stmt Provide_block Provide_spec Provide_name_spec Name_spec Hiding_spec Module_ref Provide_type_spec Provide_data_spec Data_name_spec Provide_module_spec Import_stmt Include_spec Include_name_spec Include_type_spec Include_data_spec Include_module_spec",
  maxTerm: 316,
  skippedNodes: [0,126],
  repeatNodeCount: 35,
  tokenData: "RORO",
  tokenizers: [0, pyretTokens],
  topRules: {"Program":[0,127]},
  tokenPrec: 0
})

  return module.exports;
})(fakeRequire);

function buildInst(parser, terms, nmap) {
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
    } else if (Object.prototype.hasOwnProperty.call(nmap, nm)) {
      idIsNonterm[i] = 1;
      var mapped = nmap[nm];
      idMappedName[i] = mapped;
      if (mapped === "trailing-opt-comma-binops") idWrapName[i] = "comma-binops";
      else if (mapped === "trailing-opt-comma-ann-field") idWrapName[i] = "comma-ann-field";
    } else {
      idMappedName[i] = nm.replace(/_/g, "-");
    }
  }
  return {
    parser: parser,
    spaceTerm: terms.Space,
    tokNameToTerm: tokNameToTerm,
    idIsSpace: idIsSpace,
    idIsErr: idIsErr,
    idIsNonterm: idIsNonterm,
    idWrapName: idWrapName,
    idMappedName: idMappedName
  };
}

var staticInst = null;
var baseInst = null;
function getInst(isStatic) {
  if (isStatic) {
    if (staticInst === null) staticInst = buildInst(staticParserMod.parser, staticTermsMod, staticNamemap);
    return staticInst;
  }
  if (baseInst === null) baseInst = buildInst(baseParserMod.parser, baseTermsMod, baseNamemap);
  return baseInst;
}

var scratchPosToSlot = new Int32Array(262144).fill(-1);
var scratchSlotTerm = new Int32Array(131072);
var scratchSlotEnd = new Int32Array(131072);

function parseToRnglr(toks, src, isStatic) {
  var inst = getInst(Boolean(isStatic));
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
    var tree = inst.parser.parse(src);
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
});
