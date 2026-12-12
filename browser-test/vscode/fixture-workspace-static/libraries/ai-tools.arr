use context starter2024

provide *

import error as Err
import lists as L
import math as Math
import sets as Sets
import statistics as Stats
import tables as T
import string-dict as SD

import url-file("https://raw.githubusercontent.com/bootstrapworld/starter-files/refs/heads/main/libraries/", "foundations.arr") as Foundations

include string-dict
include valueskeleton
include option
include matrices

round-digits = Foundations.round-digits
image-entropy = Foundations.image-entropy
image-luminance = Foundations.image-luminance
image-symmetry-vertical = Foundations.image-symmetry-vertical
image-symmetry-horizontal = Foundations.image-symmetry-horizontal
dominant-rgb-colors = Foundations.dominant-rgb-colors
num-words = Foundations.num-words
num-sentences = Foundations.num-sentences
num-syllables = Foundations.num-syllables
sort-strings-ci = Foundations.sort-strings-ci
string-trim = Foundations.string-trim
easy-num-repr = Foundations.easy-num-repr
num-round-to = Foundations.num-round-to

type AnyTable = Table<{ | ...Any }>
type AnyRow = Row<{ | ...Any }>

DIGITS = 10
fun rounded-exact(r :: Number) -> Number:
  num-exact(num-round-to(r, DIGITS))
end

stop-words = [list: "the", "and", "a", "that", "was", "for", "with", "not", "on", "at", "i", "had", "are", "or", "an", "they", "one", "would", "all", "there", "their", "him", "has", "when", "if", "out", "what", "up", "about", "into", "can", "other", "some", "time", "two", "then", "do", "now", "such", "man", "our", "even", "made", "after", "many", "must", "years", "much", "your", "down", "should", "of", "to", "in", "is", "he", "it", "as", "his", "be", "by", "this", "but", "from", "have", "you", "which", "were", "her", "she", "will", "we", "been", "who", "more", "no", "so", "said", "its", "than", "them", "only", "new", "could", "these", "may", "first", "any", "my", "like", "over", "me", "most", "also", "did", "before", "through", "where", "back", "way", "well", "because", "each", "people", "state", "mr", "how", "make", "still", "own", "work", "long", "both", "under", "never", "same", "while", "last", "might", "day", "since", "come", "great", "three", "go", "few", "use", "without", "place", "old", "small", "home", "went", "once", "school", "every", "united", "number", "does", "away", "water", "fact", "though", "enough", "almost", "took", "night", "system", "general", "better", "why", "end", "find", "asked", "going", "knew", "toward", "just", "those", "too", "world", "very", "good", "see", "men", "here", "get", "between", "year", "another", "being", "life", "know", "us", "off", "against", "came", "right", "states", "take", "himself", "during", "again", "around", "however", "mrs", "thought", "part", "high", "upon", "say", "used", "war", "until", "always", "something", "public", "put", "think", "head", "far", "hand", "set", "nothing", "point", "house", "later", "eyes", "next", "program", "give", "white", "room", "social", "young", "present", "order", "second", "possible", "light", "face", "important", "among", "early", "need", "within", "business", "felt", "best", "ever", "least", "got", "mind", "want", "others", "although", "open", "area", "done", "certain", "door", "different", "sense", "help", "perhaps", "group", "side", "several", "let", "national", "given", "rather", "per", "often", "god", "things", "large", "big", "become", "case", "along", "four", "power", "saw", "less", "thing", "today", "interest", "turned", "members", "family", "problem", "kind", "began", "thus", "seemed", "whole", "itself"]

MODEL_DIGITS = 4

fun add-col<C, In, Out, K, R>(t :: Table<{ [C] :: In | R }>, doc-col :: C, col-name :: K, doc-fn :: (In -> Out)) -> Table<{ [K] :: Out, [C] :: In | R }>:
  t.build-column(col-name, lam(r): doc-fn(r[doc-col]) end)
end

fun add-width<C, R>(t :: Table<{ [C] :: Image | R }>, doc-col :: C) -> Table<{ WIDTH :: Number, [C] :: Image | R }>:
  add-col(t, doc-col, "WIDTH", image-width)
end
fun add-height<C, R>(t :: Table<{ [C] :: Image | R }>, doc-col :: C) -> Table<{ HEIGHT :: Number, [C] :: Image | R }>:
  add-col(t, doc-col, "HEIGHT", image-height)
end
fun add-entropy<C, R>(t :: Table<{ [C] :: Image | R }>, doc-col :: C) -> Table<{ ENTROPY :: Number, [C] :: Image | R }>:
  add-col(t, doc-col, "ENTROPY", {(img):
      round-digits(num-exact(image-entropy(img)),
        MODEL_DIGITS)})
end
fun add-luminance<C, R>(t :: Table<{ [C] :: Image | R }>, doc-col :: C) -> Table<{ LUMINANCE :: Number, [C] :: Image | R }>:
  add-col(t, doc-col, "LUMINANCE", {(img):
      round-digits(num-exact(image-luminance(img)),
        MODEL_DIGITS)})
end
fun add-symmetry-v<C, R>(t :: Table<{ [C] :: Image | R }>, doc-col :: C) -> Table<{ "SYMMETRY-V" :: Number, [C] :: Image | R }>:
  add-col(t, doc-col, "SYMMETRY-V", {(img):
      round-digits(num-exact(image-symmetry-vertical(img)),
        MODEL_DIGITS)})
end
fun add-symmetry-h<C, R>(t :: Table<{ [C] :: Image | R }>, doc-col :: C) -> Table<{ "SYMMETRY-H" :: Number, [C] :: Image | R }>:
  add-col(t, doc-col, "SYMMETRY-H", {(img):
      round-digits(num-exact(
          image-symmetry-horizontal(img)),
        MODEL_DIGITS)})
end
fun add-color-names<C, R>(t :: Table<{ [C] :: Image | R }>, doc-col :: C) -> Table<{ "DOMINANT-RGB-COLORS" :: String, [C] :: Image | R }>:
  add-col(t, doc-col, "DOMINANT-RGB-COLORS", dominant-rgb-colors)
end

fun decorate-image-table<C, R>(t :: Table<{ [C] :: Image | R }>, doc-col :: C) -> Table<{ "DOMINANT-RGB-COLORS" :: String, "SYMMETRY-H" :: Number, "SYMMETRY-V" :: Number, ENTROPY :: Number, LUMINANCE :: Number, HEIGHT :: Number, WIDTH :: Number, [C] :: Image | R }>:
  add-color-names(add-symmetry-h(add-symmetry-v(add-entropy(add-luminance(add-height(add-width(t, doc-col), doc-col), doc-col), doc-col), doc-col), doc-col), doc-col)
end

fun text-grade(txt :: String) -> Number:
  total-words = num-words(txt)
  total-sentences = num-sentences(txt)
  total-syllables = num-syllables(txt)
  words-per-sentence = total-words / total-sentences
  syllables-per-word = (total-syllables / total-words)
  flesch-kincaid = ((0.39 * words-per-sentence) + (11.8 * syllables-per-word)) - 15.59
  rounded-exact(flesch-kincaid)
end

fun text-streak(str :: String, target :: String) -> Number:
  words = string-split-all(str, " ")
  init-state = { current: 0, max-seen: 0 }

  final-stats = for fold(acc from init-state, w from words):
    if w == target:
      new-current = acc.current + 1
      { current: new-current, max-seen: num-max(new-current, acc.max-seen) }
    else:
      { current: 0,           max-seen: acc.max-seen                       }
    end
  end
  final-stats.max-seen
end

fun add-length<C, R>(t :: Table<{ [C] :: String | R }>, doc-col :: C) -> Table<{ LENGTH :: Number, [C] :: String | R }>: add-col(t, doc-col, "LENGTH", string-length) end
fun add-words<C, R>(t :: Table<{ [C] :: String | R }>, doc-col :: C) -> Table<{ WORDS :: Number, [C] :: String | R }>: add-col(t, doc-col, "WORDS", num-words) end
fun add-syllables<C, R>(t :: Table<{ [C] :: String | R }>, doc-col :: C) -> Table<{ SYLLABLES :: Number, [C] :: String | R }>: add-col(t, doc-col, "SYLLABLES", num-syllables) end
fun add-sentences<C, R>(t :: Table<{ [C] :: String | R }>, doc-col :: C) -> Table<{ SENTENCES :: Number, [C] :: String | R }>: add-col(t, doc-col, "SENTENCES", num-sentences) end
fun add-grade<C, R>(t :: Table<{ [C] :: String | R }>, doc-col :: C) -> Table<{ "GRADE-LEVEL" :: Number, [C] :: String | R }>: add-col(t, doc-col, "GRADE-LEVEL", text-grade) end

fun decorate-text-table<C, R>(t :: Table<{ [C] :: String | R }>, doc-col :: C) -> Table<{ "GRADE-LEVEL" :: Number, SENTENCES :: Number, SYLLABLES :: Number, WORDS :: Number, LENGTH :: Number, [C] :: String | R }>:
  add-grade(add-sentences(add-syllables(add-words(add-length(t, doc-col), doc-col), doc-col), doc-col), doc-col)
end

fun is-non-empty-string(w :: String) -> Boolean:  w <> '' end
fun is-non-punct(c :: String) -> Boolean block:

  lower-case-a-cp = string-to-code-point('a')
  lower-case-z-cp = string-to-code-point('z')
  upper-case-a-cp = string-to-code-point('A')
  upper-case-z-cp = string-to-code-point('Z')
  if (c == ' ') or (c == '\n'): true
  else:
    c-cp = string-to-code-point(c)
    ((c-cp >= lower-case-a-cp) and (c-cp <= lower-case-z-cp)) or
    ((c-cp >= upper-case-a-cp) and (c-cp <= upper-case-z-cp))
  end
end

fun replace-newlines(s :: String) -> String:
  if s == '\n': " " else: s end
end

fun lowercase(s :: String) -> String:
  string-explode(string-to-lower(s)).join-str("")
end

fun remove-punct(s :: String) -> String:
  string-explode(s)
    .filter(is-non-punct)
    .filter(is-non-empty-string)
    .join-str("")
end

fun find-punct-list(s :: String) -> List<String>:
  string-explode(s)
    .filter(lam(x): not(is-non-punct(x)) end)
    .filter(is-non-empty-string)
end

fun remove-stop-words(s :: String) -> String:
  string-split-all(s, " ")
    .filter({(w): not(stop-words.member(w))})
    .filter(is-non-empty-string)
    .join-str(" ")
end

fun normalize-text-table<C, R>(t :: Table<{ [C] :: String | R }>, col :: C) -> Table<{ [C] :: String | R }>:
  t.transform-column(
    col,
    {(txt): remove-stop-words(remove-punct(lowercase(txt)))}
    )
end

fun massage-string(w :: String) -> String block:
  lowercase-chars = string-explode(string-to-lower(w)).map(replace-newlines)
  fold({(a, b): a + b }, '', lowercase-chars.filter(is-non-punct))
end

fun is-all-uppercase(s :: String) -> Boolean:
  (string-length(s) > 0) and
  (string-to-upper(s) == s)
end

restricted-cols = [list: "ID", "DOC", "LIKED", "DISLIKED", "TAGS", "SIMILARITTY", "STRENGTH", "COLOR-NAMES", "NORMALIZED"]
fun get-unrestricted-cols<R>(r :: Row<{ | R }>) -> List<String>:
  r.get-column-names().filter({(c):
      not(restricted-cols.any({(rc): string-contains(c, rc) or is-all-uppercase(c)}))})
end

fun add-bag-cols(t :: AnyTable, col :: String) -> AnyTable block:
  fun list-of-words-to-sd(xx :: List<String>) -> SD.StringDict<Number> block:
    msd :: SD.MutableStringDict<Number> = [SD.mutable-string-dict:]
    for each(x from xx):
      old-value = cases(Option) (msd.get-now(x)):
        | none => 0
        | some(v) => v
      end
      msd.set-now(x, old-value + 1)
    end
    msd.freeze()
  end

  all-word-lists = t.column(col).map(lam(s): string-split-all(to-string(s), ' ') end)

  unique-words = all-word-lists.foldl(
    lam(word-list, acc):
      word-list.foldl(lam(w, shadow acc): acc.add(w) end, acc)
    end,
    Sets.list-to-set([list:]))
    .to-list()

  sort-strings-ci(unique-words).foldl(
    lam(word, shadow t :: AnyTable) -> AnyTable:
      t.build-column(word, lam(r :: AnyRow):
          words = string-split-all(to-string(r[col]), ' ')
          sd = list-of-words-to-sd(words)
          cases(Option) sd.get(word):
            | none => 0
            | some(shadow count) => count
          end
        end)
    end,
    t)
    .drop(col)
end

fun add-longest-snap<R>(t :: Table<{ DOC :: String | R }>) -> Table<{ "longest 🫰" :: Number, DOC :: String | R }>:
  t.build-column("longest 🫰", lam(r): text-streak(r["DOC"], "🫰") end)
end
fun add-longest-clap<R>(t :: Table<{ DOC :: String | R }>) -> Table<{ "longest 👏" :: Number, DOC :: String | R }>:
  t.build-column("longest 👏", lam(r): text-streak(r["DOC"], "👏") end)
end
fun add-longest-stomp<R>(t :: Table<{ DOC :: String | R }>) -> Table<{ "longest 🦶" :: Number, DOC :: String | R }>:
  t.build-column("longest 🦶", lam(r): text-streak(r["DOC"], "🦶") end)
end

fun decorate-song-table<R>(t :: Table<{ DOC :: String | R }>, _doc-col :: Any) -> Table<{ "longest 👏" :: Number, "longest 🫰" :: Number, DOC :: String | R }>:
  add-longest-clap(add-longest-snap(t))
end

fun liked-ids(t :: AnyTable) -> List<String>:
  t.filter({(r :: AnyRow): check-bool(r["LIKED"])}).column("ID").map(to-string)
end
fun disliked-ids(t :: AnyTable) -> List<String>:
  t.filter({(r :: AnyRow): check-bool(r["DISLIKED"])}).column("ID").map(to-string)
end
fun tagged-ids(t :: AnyTable, tag :: String) -> List<String>:
  t.filter({(r :: AnyRow): string-split-all(to-string(r["TAGS"]), ",").map(string-trim).member(tag) })
    .column("ID").map(to-string)
end

fun add-centroid(t :: AnyTable, name :: String, ids :: List<String>) -> AnyTable block:
  matching = t.filter({(r :: AnyRow): member(ids, to-string(r["ID"]))})

  tuples = matching.column-names().map({(c) -> {String; Any}:
      if c == "ID": {"ID"; name + " CENTROID"}
      else if c == "DOC": {"DOC"; nothing}
      else if c == "LIKED": {"LIKED"; false}
      else if c == "DISLIKED": {"DISLIKED"; false}
      else if restricted-cols.member(c): {c; ""}
      else: {c; rounded-exact(Stats.mean(matching.get-column(c).map(check-num)))}
      end
    })
  centroid = T.raw-row.make(raw-array-from-list(tuples))

  t.add-row(centroid)
end

fun recommend(t :: AnyTable) -> AnyTable block:
  likes    = liked-ids(t)
  dislikes = disliked-ids(t)

  when (likes.length() + dislikes.length()) == 0:
    raise(Err.message-exception("No recommendations could be computed without at least one RATING"))
  end

  cols = get-unrestricted-cols(t.row-n(0))

  t1 :: AnyTable = if likes.length() > 0:
    w-liked-centroid = add-centroid(t, "LIKE", likes)
    cosine-similarity(w-liked-centroid, "LIKE CENTROID", cols)
      .rename-column("cosine-similarity", "LIKE-DIST")
  else:
    t.build-column("LIKE-DIST", {(r): 0})
  end
  t2 :: AnyTable = if dislikes.length() > 0:
    w-disliked-centroid = add-centroid(t1, "DISLIKE", dislikes)
    cosine-similarity(w-disliked-centroid, "DISLIKE CENTROID", cols)
      .rename-column("cosine-similarity", "DISLIKE-DIST")
  else:
    t1.build-column("DISLIKE-DIST", {(r): 0})
  end

  unrated = t2
    .filter({(r :: AnyRow): (r["ID"] <> "LIKE CENTROID") and (r["ID"] <> "DISLIKE CENTROID")})

  unrated
    .build-column("STRENGTH", {(r :: AnyRow): check-num(r["LIKE-DIST"]) - check-num(r["DISLIKE-DIST"])})
    .order-by("STRENGTH", false)
end

fun search-by-tag(t :: AnyTable, tags :: List<String>) -> AnyTable block:
  cols = get-unrestricted-cols(t.row-n(0))

  fun add-tag-score(tag :: String, shadow t :: AnyTable) -> AnyTable:
    matching-ids = tagged-ids(t, tag)
    t-w-centroid = add-centroid(t, "TAG", matching-ids)
    scored = angle-similarity(t-w-centroid, "TAG CENTROID", cols)
      .filter({(r :: AnyRow): r["ID"] <> "TAG CENTROID"})
    if t.column-names().member("score"):
      scored.build-column("score2", {(r :: AnyRow): check-num(r["score"]) + check-num(r["angle-similarity"])})
        .drop("angle-similarity")
        .drop("score")
        .rename-column("score2", "score")
    else:
      scored.rename-column("angle-similarity", "score")
    end
  end

  matched-ids = tags.foldl(lam(tag, acc): acc + tagged-ids(t, tag) end, [list: ])

  scored = tags.foldl(add-tag-score, t)

  direct = T.sort-by-col(scored.filter({(r :: AnyRow): matched-ids.member(to-string(r["ID"]))}), "score", true)
  rest   = T.sort-by-col(scored.filter({(r :: AnyRow): not(matched-ids.member(to-string(r["ID"]))) }), "score", true)

  direct.stack(rest).drop("score")
end

fun dot-product(
    sd1 :: SD.StringDict<Number>,
    sd2 :: SD.StringDict<Number>)
  -> Number block:
  var n = 0
  for each(key from sd1.keys-list()) block:
    if sd2.has-key(key):
      n := n + (sd1.get-value(key) * sd2.get-value(key))
    else: false
    end
  end
  n
end

fun row-to-dict(cols :: List<String>, r :: AnyRow) -> SD.StringDict<Number>:
  cases (List) cols:
    | empty => [SD.string-dict:]
    | link(col, rest) =>
      row-to-dict(rest, r).set(col, num-exact(check-num(r[col])))
  end
end

fun pull-seed-to-top(t :: AnyTable, id :: String) -> AnyTable block:
  t-w-seed = t.filter({(r :: AnyRow): to-string(r["ID"]) == id})
  rest     = t.filter({(r :: AnyRow): to-string(r["ID"]) <> id})
  t-w-seed.stack(rest)
end

fun simple-similarity(t :: AnyTable, id :: String, cols :: List<String>) -> AnyTable block:
  when not(t.column("ID").map(to-string).member(id)):
    raise(Err.message-exception("Could not find ID '" + id + "' in this table" ))
  end
  fun helper(r1 :: AnyRow, r2 :: AnyRow) -> Number block:
    vals1 = cols.map({(c): r1[c]})
    vals2 = cols.map({(c): r2[c]})
    if (vals1 == vals2): 1 else: 0 end
  end
  compare-to = t.filter({(r :: AnyRow): to-string(r["ID"]) == id}).row-n(0)
  fun compare-row(r :: AnyRow) -> Number: helper(r, compare-to) end
  results = t.build-column("simple-similarity", compare-row).order-by("simple-similarity", false)
  pull-seed-to-top(results, id)
end

fun distance-similarity(t :: AnyTable, id :: String, cols :: List<String>) -> AnyTable block:
  when not(t.column("ID").map(to-string).member(id)):
    raise(Err.message-exception("Could not find ID '" + id + "' in this table" ))
  end

  fun helper(r1 :: AnyRow, r2 :: AnyRow) -> Number block:
    vals1 = cols.map({(c): check-num(r1[c])})
    vals2 = cols.map({(c): check-num(r2[c])})
    if cols.length() == 1:
      abs(vals1.get(0) - vals2.get(0))
    else:
      sum-of-squares = L.fold2(lam(acc, vA, vB): acc + sqr(vA - vB) end,
        0,
        vals1,
        vals2)
      rounded-exact(sqrt(sum-of-squares))
    end
  end

  compare-to = t.filter({(r :: AnyRow): to-string(r["ID"]) == id}).row-n(0)
  fun compare-row(r :: AnyRow) -> Number: helper(r, compare-to) end
  results = t.build-column("distance-similarity", compare-row).order-by("distance-similarity", true)
  pull-seed-to-top(results, id)
end

fun all-cols-similarity(t :: AnyTable, id :: String) -> AnyTable block:
  r = t.row-n(0)
  cols = get-unrestricted-cols(r).filter({(c): is-number(r[c])})
  when cols.length() == 0:
    raise(Err.message-exception("all-cols-similarity ignores certain columns (" + restricted-cols.join-str(", ") + "), but no other numeric columns were found"))
  end
  when not(t.column("ID").map(to-string).member(id)):
    raise(Err.message-exception("Could not find ID '" + id + "' in this table" ))
  end
  results = angle-similarity(t, id, cols)
  pull-seed-to-top(results, id)
end

fun row-cosine-similarity(r1 :: AnyRow, r2 :: AnyRow, cols :: List<String>) -> Number block:
  sd1 = row-to-dict(cols, r1)
  sd2 = row-to-dict(cols, r2)

  if sd1 == sd2:
    1
  else:
    magnitude-product = sqrt(dot-product(sd1, sd1)) * sqrt(dot-product(sd2, sd2))
    if num-exact(magnitude-product) == 0:
      raise(Err.message-exception("One of the vectors being compared is zero, so I can't calculate its similarity. Does one of your rows have all zero values?"))
    else:
      rounded-exact(dot-product(sd1, sd2) / magnitude-product)
    end
  end
end

fun cosine-similarity(t :: AnyTable, id :: String, cols :: List<String>) -> AnyTable block:
  when not(t.column("ID").map(to-string).member(id)):
    raise(Err.message-exception("Could not find ID '" + id + "' in this table" ))
  end
  compare-to = t.filter({(r :: AnyRow): to-string(r["ID"]) == id}).row-n(0)
  fun compare-row(r :: AnyRow) -> Number: row-cosine-similarity(r, compare-to, cols) end
  results = t.build-column("cosine-similarity", compare-row).order-by("cosine-similarity", false)
  pull-seed-to-top(results, id)
end

fun angle-similarity(t :: AnyTable, id :: String, cols :: List<String>) -> AnyTable block:
  when not(t.column("ID").map(to-string).member(id)):
    raise(Err.message-exception("Could not find ID '" + id + "' in this table" ))
  end
  fun helper(r1 :: AnyRow, r2 :: AnyRow) -> Number:
    rounded-exact((num-acos(row-cosine-similarity(r1, r2, cols)) * 180) / PI)
  end
  compare-to = t.filter({(r :: AnyRow): to-string(r["ID"]) == id}).row-n(0)
  fun compare-row(r :: AnyRow) -> Number: helper(r, compare-to) end
  t.build-column("angle-similarity", compare-row).order-by("angle-similarity", true)
end

fun simple-clustering(d :: List<Number>, n-clusters :: Number) -> List<{Number; Number}>:

  if (d.length() == 0) or (n-clusters <= 0):
    [list: ]
  else:
    sorted-data = d.sort()
    len = sorted-data.length()
    chunk-size = num-ceiling(len / n-clusters)
    indices = L.range(0, n-clusters)
    L.filter-map(lam(i :: Number) -> Option<{Number; Number}>:
        start-index = i * chunk-size
        chunk = sorted-data.take(num-min(len, start-index + chunk-size)).drop(start-index)
        if chunk.length() > 0:
          some({ chunk.get(0); chunk.last() })
        else:
          none
        end
      end, indices)
  end
end

fun dist(a :: Number, b :: Number) -> Number: abs(a - b) end

fun find-closest(val :: Number, centroids :: List<Number>) -> Number:
  centroids.rest.foldl(lam(best, current):
      if dist(val, current) < dist(val, best): current else: best end
    end, centroids.first)
end

fun k-means-clustering(points :: List<Number>, n-clusters :: Number) -> List<{Number; Number}>:
  fun run-iterations(centroids :: List<Number>, gas :: Number) -> List<{ val :: Number, center :: Number }>:
    assignments = points.map(lam(v): {val: v, center: find-closest(v, centroids)} end)
    new-centroids = centroids.map(lam(c):
        shadow group = assignments.filter(lam(a): a.center == c end).map(lam(a): a.val end)
        if group.length() > 0:
          group.foldl(lam(acc, v): acc + v end, 0) / group.length()
        else: c
        end
      end)
    if (new-centroids == centroids) or (gas <= 0): assignments
    else: run-iterations(new-centroids, gas - 1)
    end
  end

  final-assignments = run-iterations(points.take(n-clusters), 10)
  final-centers = Sets.list-to-list-set(final-assignments.map(lam(a): a.center end)).to-list()

  final-centers
    .map(lam(c):
      cluster = final-assignments.filter(lam(a): a.center == c end).map(lam(a): a.val end).sort()
      {cluster.get(0); cluster.last()}
    end)
    .sort-by({(a :: {Number; Number}, b :: {Number; Number}): a.{0} < b.{0}}, {(a, b): a == b})
end

fun get-boundary-thresholds(intervals :: List<{Number; Number}>) -> List<Number>:

  fun find-midpoints(curr-intervals :: List<{Number; Number}>) -> List<Number>:
    cases(List) curr-intervals:
      | empty => empty
      | link(first-int, rest-int) =>
        if rest-int.length() == 0: empty
        else:
          next-int = rest-int.get(0)
          link((first-int.{1} + next-int.{0}) / 2, find-midpoints(rest-int))
        end
    end
  end
  if intervals.length() <= 1: empty
  else:
    find-midpoints(intervals.sort-by({(a :: {Number; Number}, b :: {Number; Number}): a.{0} < b.{0}}, {(a, b): a == b}))
  end
end

fun cluster-by-fn<R>(t :: Table<{ | R }>, col :: String, n-clusters :: Number, clustering-fn :: (List<Number>, Number -> List<{Number; Number}>)) -> Table<{ interval :: String, subtable :: Table<{ | R }> }>:

  any-t :: AnyTable = t
  col-nums = any-t.get-column(col).map(check-num)
  values = Sets.list-to-list-set(col-nums).to-list()
  intervals = clustering-fn(col-nums, n-clusters)
  splits = get-boundary-thresholds(intervals).push(Math.max(values) + 1).sort()
  var prev-split = Math.min(values)
  init-grouped :: Table<{ interval :: String, subtable :: Table<{ | R }> }> = table: interval :: String, subtable :: Table<{ | R }> end
  for fold(shadow grouped from init-grouped, s from splits) block:
    subtable_ = T.sort-by-col(t.filter(lam(r):
      val = cases(Option) r.get(col):
        | some(v) => check-num(v)
        | none => 0
      end
      (val < s) and (val >= prev-split)
    end), col, true)
    label = easy-num-repr(prev-split, 4) + " >= " + col + " < " + easy-num-repr(s, 4)
    prev-split := s
    grouped.stack(table: interval :: String, subtable :: Table<{ | R }>
        row: label, subtable_
      end)
  end
end

fun k-means-cluster-col<R>(t :: Table<{ | R }>, col :: String, n-clusters :: Number) -> Table<{ interval :: String, subtable :: Table<{ | R }> }>:
  cluster-by-fn(t, col, n-clusters, k-means-clustering)
end

fun simple-cluster-col<R>(t :: Table<{ | R }>, col :: String, n-clusters :: Number) -> Table<{ interval :: String, subtable :: Table<{ | R }> }>:
  cluster-by-fn(t, col, n-clusters, simple-clustering)
end

fun prefix-lines(lines :: List<String>, first-prefix :: String, cont-prefix :: String) -> List<String>:
  cases(List) lines:
    | empty => empty
    | link(first, rest) =>
      link(first-prefix + first, rest.map(lam(l): cont-prefix + l end))
  end
end

data SplitVal:
  | split-quant(threshold :: Number)
  | split-cats(vals :: List<Any>)
end

fun render-split-atom(x :: Any) -> String:
  if is-boolean(x): to-string(x)
  else if is-number(x): easy-num-repr(check-num(x), 8)
  else: "\"" + to-string(x) + "\""
  end
end

data DecisionTree:
  | decide(label :: String)
  | node(
      col :: String,
      is-quant :: Boolean,
      val :: SplitVal,
      splitter :: (AnyRow -> Boolean),
      yes :: DecisionTree,
      no :: DecisionTree)

sharing:
  method classify(self, r :: AnyRow) -> String:
    cases(DecisionTree) self:
      | decide(lbl) => lbl
      | node(col, is-quant, val, splitter, yes, no) =>
        if splitter(r): yes.classify(r)
        else: no.classify(r)
        end
    end
  end,

  method to-fun(self) -> (AnyRow -> String):
    lam(r :: AnyRow): self.classify(r) end
  end,

  method _output(self) -> ValueSkeleton block:
    fun to-lines(tree :: DecisionTree) -> List<String>:
      cases(DecisionTree) tree:
        | decide(lbl) => [list: "→ " + lbl]
        | node(col, is-quant, val, splitter, yes, no) =>
          header = cases(SplitVal) val:
            | split-quant(thr) =>
              col + " < " + easy-num-repr(thr, 8) + "?"
            | split-cats(vs) =>
              if vs.length() == 1:
                col + " == " + render-split-atom(vs.first) + "?"
              else:
                col + " in {" + vs.map(render-split-atom).join-str(", ") + "}?"
              end
          end
          yes-lines = prefix-lines(to-lines(yes),     "├true─ ", "│   ")
          no-lines  = prefix-lines(to-lines(no), "└false─ ", "    ")
          [list: header] + yes-lines + no-lines
      end
    end
    print(to-lines(self).join-str("\n"))
    vs-value(circle(1, "solid", "transparent"))
  end
end

fun dt-fun<R>(tree :: DecisionTree) -> (Row<{ | R }> -> String):
  lam(r :: Row<{ | R }>): tree.classify(r) end
end

fun dt-code(c :: DecisionTree) -> Image block:
  fun to-lines(tree :: DecisionTree) -> List<String>:
    cases(DecisionTree) tree block:
      | decide(lbl) => [list: "\"" + lbl + "\""]
      | node(col, is-quant, val, splitter, yes, no) =>
        header = cases(SplitVal) val:
          | split-quant(thr) =>
            "if r[\"" + col + "\"] < " + easy-num-repr(thr, 8) + ":"
          | split-cats(vs) =>
            if vs.length() == 1:
              "if r[\"" + col + "\"] == " + render-split-atom(vs.first) + ":"
            else:
              conditions = vs.map(lam(x):
                  "(r[\"" + col + "\"] == " + render-split-atom(x) + ")"
                end).join-str(" or ")
              "if " + conditions + ":"
            end
        end
        yes-lines = prefix-lines(to-lines(yes), "   ", "   ")
        no-lines  = prefix-lines(to-lines(no), "   ", "   ")
        [list: header] + yes-lines + [list: "else:"] + no-lines + [list: "end"]
    end
  end
  classifier-fn-lines = [list: "fun classifier(r):"] +
  to-lines(c).map({(l): "  " + l}) +
  [list: "end"]
  print(classifier-fn-lines.join-str("\n"))
  circle(1, "solid", "transparent")
end

data SplitInfo:
  | quant-split(col :: String, threshold :: Number, low :: AnyTable, high :: AnyTable, err :: Number)
  | cat-subset-split(col :: String, vals :: List<Any>, yes :: AnyTable, no :: AnyTable, err :: Number)
end

fun split-err(s :: SplitInfo) -> Number:
  cases(SplitInfo) s:
    | quant-split(_, _, _, _, e)      => e
    | cat-subset-split(_, _, _, _, e) => e
  end
end

fun prune-or-node(
    yes-tree :: DecisionTree,
    no-tree  :: DecisionTree,
    full-node :: DecisionTree
    ) -> DecisionTree:
  cases(DecisionTree) yes-tree:
    | decide(yl) =>
      cases(DecisionTree) no-tree:
        | decide(nl) => if yl == nl: yes-tree else: full-node end
        | else      => full-node
      end
    | else => full-node
  end
end

fun find-best-quant-split(t :: AnyTable, col :: String, label-col :: String) -> Option<SplitInfo>:

  col-vals = t.get-column(col).map(check-num)
  labels   = t.get-column(label-col)
  n        = col-vals.length()
  if n < 2: none
  else:
    pairs = L.map2(lam(v :: Number, l :: Any) -> {Number; Any}: {v; l} end, col-vals, labels)
      .sort-by({(a :: {Number; Any}, b :: {Number; Any}): a.{0} < b.{0}}, {(a :: {Number; Any}, b :: {Number; Any}): a.{0} == b.{0}})

    init-hist :: SD.StringDict<Number> = [string-dict:]
    overall = labels.foldl(lam(l, acc :: SD.StringDict<Number>) -> SD.StringDict<Number>:
        k = to-string(l)
        cases(Option) acc.get(k):
          | none    => acc.set(k, 1)
          | some(m) => acc.set(k, m + 1)
        end
      end, init-hist)

    fun max-val(d :: SD.StringDict<Number>) -> Number:
      d.keys-list().foldl(lam(k, m): num-max(d.get-value(k), m) end, 0)
    end

    fun sweep(rest :: List<{Number; Any}>, prev-val :: Option<Number>, left-c :: SD.StringDict<Number>, right-c :: SD.StringDict<Number>, left-n :: Number, right-n :: Number, best :: Option<{ thr :: Number, err :: Number }>) -> Option<{ thr :: Number, err :: Number }>:
      cases(List) rest:
        | empty => best
        | link(cur, more) =>
          cv = cur.{0}
          cl = cur.{1}
          new-best = cases(Option) prev-val:
            | none    => best
            | some(pv) =>
              if cv > pv:
                err = (left-n - max-val(left-c)) + (right-n - max-val(right-c))
                thr = (pv + cv) / 2
                cases(Option) best:
                  | none    => some({thr: thr, err: err})
                  | some(b) => if err < b.err: some({thr: thr, err: err}) else: best end
                end
              else: best
              end
          end
          k = to-string(cl)
          nl = cases(Option) left-c.get(k):
            | none    => left-c.set(k, 1)
            | some(m) => left-c.set(k, m + 1)
          end
          nr = cases(Option) right-c.get(k):
            | none    => right-c
            | some(m) => right-c.set(k, m - 1)
          end
          sweep(more, some(cv), nl, nr, left-n + 1, right-n - 1, new-best)
      end
    end

    best-split = sweep(pairs, none, init-hist, overall, 0, n, none)

    cases(Option) best-split:
      | none => none
      | some(b) =>
        low  = t.filter(lam(r :: AnyRow): check-num(r[col]) < b.thr end)
        high = t.filter(lam(r :: AnyRow): check-num(r[col]) >= b.thr end)
        if (low.length() == 0) or (high.length() == 0): none
        else: some(quant-split(col, b.thr, low, high, b.err))
        end
    end
  end
end

fun find-best-cat-split(t :: AnyTable, col :: String, label-col :: String) -> Option<SplitInfo>:
  col-vals = t.get-column(col)
  labels   = t.get-column(label-col)
  total    = col-vals.length()

  init-hist :: SD.StringDict<Number> = [string-dict:]
  init-by-val :: SD.StringDict<{ orig :: Any, total :: Number, lbls :: SD.StringDict<Number> }> = [string-dict:]
  stats = L.fold2(lam(acc, c, l):
      ck = to-string(c)
      lk = to-string(l)
      new-overall = cases(Option) acc.overall.get(lk):
        | none    => acc.overall.set(lk, 1)
        | some(n) => acc.overall.set(lk, n + 1)
      end
      cur = cases(Option) acc.by-val.get(ck):
        | none    => {orig: c, total: 0, lbls: init-hist}
        | some(r) => r
      end
      new-lbls = cases(Option) cur.lbls.get(lk):
        | none    => cur.lbls.set(lk, 1)
        | some(n) => cur.lbls.set(lk, n + 1)
      end
      new-cur = {orig: cur.orig, total: cur.total + 1, lbls: new-lbls}
      {by-val: acc.by-val.set(ck, new-cur), overall: new-overall}
    end, {by-val: init-by-val, overall: init-hist}, col-vals, labels)

  fun max-val(d :: SD.StringDict<Number>) -> Number:
    d.keys-list().foldl(lam(k, m): num-max(d.get-value(k), m) end, 0)
  end
  fun add-counts(hist :: SD.StringDict<Number>, lbls :: SD.StringDict<Number>) -> SD.StringDict<Number>:
    lbls.keys-list().foldl(lam(lk, acc):
        v = lbls.get-value(lk)
        cases(Option) acc.get(lk):
          | none    => acc.set(lk, v)
          | some(m) => acc.set(lk, m + v)
        end
      end, hist)
  end
  fun sub-counts(hist :: SD.StringDict<Number>, lbls :: SD.StringDict<Number>) -> SD.StringDict<Number>:
    lbls.keys-list().foldl(lam(lk, acc):
        v = lbls.get-value(lk)
        cases(Option) acc.get(lk):
          | none    => acc
          | some(m) => acc.set(lk, m - v)
        end
      end, hist)
  end

  distinct-keys = stats.by-val.keys-list()
  if distinct-keys.length() <= 1: none
  else:
    overall-keys = stats.overall.keys-list()
    ref-key = overall-keys.foldl(lam(k, b):
        if stats.overall.get-value(k) > stats.overall.get-value(b): k else: b end
      end, overall-keys.first)

    keyed-vals = distinct-keys.map(lam(ck):
        s = stats.by-val.get-value(ck)
        ref-count = cases(Option) s.lbls.get(ref-key):
          | none    => 0
          | some(n) => n
        end
        {key: ck, orig: s.orig, total: s.total, lbls: s.lbls, frac: ref-count / s.total}
      end)
      .sort-by({(a, b): a.frac < b.frac}, {(a, b): a.frac == b.frac})

    fun sweep(rest :: List<{ key :: String, orig :: Any, total :: Number, lbls :: SD.StringDict<Number>, frac :: Number }>, left-c :: SD.StringDict<Number>, right-c :: SD.StringDict<Number>, left-n :: Number, right-n :: Number, pkeys :: List<String>, porigs :: List<Any>, best :: Option<{ err :: Number, keys :: List<String>, origs :: List<Any> }>) -> Option<{ err :: Number, keys :: List<String>, origs :: List<Any> }>:
      cases(List) rest:
        | empty => best
        | link(cur, more) =>
          new-left-c  = add-counts(left-c, cur.lbls)
          new-right-c = sub-counts(right-c, cur.lbls)
          new-left-n  = left-n + cur.total
          new-right-n = right-n - cur.total
          new-pkeys   = link(cur.key, pkeys)
          new-porigs  = link(cur.orig, porigs)
          new-best = cases(List) more:
            | empty      => best
            | link(_, _) =>
              err = (new-left-n - max-val(new-left-c)) + (new-right-n - max-val(new-right-c))
              cand = some({err: err, keys: new-pkeys, origs: new-porigs})
              cases(Option) best:
                | none    => cand
                | some(b) => if err < b.err: cand else: best end
              end
          end
          sweep(more, new-left-c, new-right-c, new-left-n, new-right-n, new-pkeys, new-porigs, new-best)
      end
    end

    best-prefix = sweep(keyed-vals, init-hist, stats.overall, 0, total, empty, empty, none)

    cases(Option) best-prefix:
      | none => none
      | some(b) =>
        init-bool-dict :: SD.StringDict<Boolean> = [string-dict:]
        yes-key-set = b.keys.foldl(lam(k, d :: SD.StringDict<Boolean>): d.set(k, true) end, init-bool-dict)
        yes-t = t.filter(lam(r :: AnyRow): yes-key-set.has-key(to-string(r[col])) end)
        no-t  = t.filter(lam(r :: AnyRow): not(yes-key-set.has-key(to-string(r[col]))) end)
        if (yes-t.length() == 0) or (no-t.length() == 0): none
        else: some(cat-subset-split(col, b.origs, yes-t, no-t, b.err))
        end
    end
  end
end

fun find-best-split(t :: AnyTable, label-col :: String, quant-cols :: List<String>, cat-cols :: List<String>) -> Option<SplitInfo>:
  cat-bias   = 0.0
  quant-bias = 0.0
  fun effective-err(s :: SplitInfo) -> Number:
    cases(SplitInfo) s:
      | quant-split(_, _, _, _, e)      => e * (1 - quant-bias)
      | cat-subset-split(_, _, _, _, e) => e * (1 - cat-bias)
    end
  end
  all-candidates =
    cat-cols.map(lam(col): find-best-cat-split(t, col, label-col) end)
    + quant-cols.map(lam(col): find-best-quant-split(t, col, label-col) end)
  all-candidates.foldl(lam(candidate, best-so-far):
      cases(Option) candidate:
        | none => best-so-far
        | some(c) =>
          cases(Option) best-so-far:
            | none    => candidate
            | some(b) => if effective-err(c) < effective-err(b): candidate else: best-so-far end
          end
      end
    end, none)
end

fun build-tree(t :: AnyTable, cols :: List<String>, label-col :: String, max-depth :: Number) -> DecisionTree:
  first-row = t.row-n(0)
  quant-cols = cols.filter(lam(c): is-number(first-row[c]) end)
  cat-cols   = cols.filter(lam(c): not(is-number(first-row[c])) end)

  fun iter(shadow t :: AnyTable, shadow max-depth :: Number) -> DecisionTree:
    unique-labels = L.distinct(t.get-column(label-col))
    if (unique-labels.length() <= 1) or (max-depth <= 0):
      decide(most-common(t, label-col))
    else:
      cases(Option) find-best-split(t, label-col, quant-cols, cat-cols):
        | none => decide(most-common(t, label-col))
        | some(s) =>
          cases(SplitInfo) s:
            | quant-split(col, threshold, low, high, _) =>
              yes-tree = iter(low,  max-depth - 1)
              no-tree  = iter(high, max-depth - 1)
              full = node(col, true, split-quant(threshold), {(r :: AnyRow): check-num(r[col]) < threshold}, yes-tree, no-tree)
              prune-or-node(yes-tree, no-tree, full)
            | cat-subset-split(col, vals, yes-t, no-t, _) =>
              flip       = ((vals.length() == 1)
                and is-boolean(vals.first)
                and (vals.first == false))
              true-any :: Any = true
              norm-vals  = if flip: [list: true-any] else: vals  end
              norm-yes-t = if flip: no-t         else: yes-t end
              norm-no-t  = if flip: yes-t        else: no-t  end
              vals-keys = norm-vals.map(to-string)
              yes-tree = iter(norm-yes-t, max-depth - 1)
              no-tree  = iter(norm-no-t,  max-depth - 1)
              full = node(col, false, split-cats(norm-vals), {(r :: AnyRow): vals-keys.member(to-string(r[col]))}, yes-tree, no-tree)
              prune-or-node(yes-tree, no-tree, full)
          end
      end
    end
  end
  iter(t, max-depth)
end

fun most-common(t :: AnyTable, col :: String) -> String:
  vals = t.get-column(col)
  if vals.length() == 0: "unknown"
  else:
    init-counts :: SD.StringDict<Number> = [string-dict:]
    result = vals.foldl(lam(v, acc):
        key = to-string(v)
        new-count = cases(Option) acc.counts.get(key):
          | none    => 1
          | some(n) => n + 1
        end
        new-counts = acc.counts.set(key, new-count)
        new-best = if new-count > acc.best-count: {best: v, best-count: new-count}
        else: {best: acc.best, best-count: acc.best-count}
        end
        {counts: new-counts, best: new-best.best, best-count: new-best.best-count}
      end, {counts: init-counts, best: vals.first, best-count: 0})
    to-string(result.best)
  end
end

fun classify<R>(t :: Table<{ | R }>, col :: String, classifier :: (Row<{ | R }> -> String)) -> AnyTable block:
  new-col = col + " (predicted)"
  p-table :: AnyTable = t.build-column(new-col, classifier)
  if (t.column-names().member(col)):
    test-f = {(r :: AnyRow): if (r[col] == r[new-col]): "✅" else: "❌" end}
    new-cols = t.column-names()
      .filter({(s): s <> col})
      .append([list: col, new-col, "Correct?"])
    p-table.build-column("Correct?", test-f)
      .select-columns(new-cols)
  else:
    p-table
  end
end

fun confusion-matrix<R>(t :: Table<{ | R }>, col :: String, classifier :: (Row<{ | R }> -> String)) -> AnyTable:
  any-t :: AnyTable = t
  labels = L.distinct(any-t.get-column(col).map(to-string)).sort()
  fun actual-rows(actual-val :: String) -> Table<{ | R }>:
    t.filter(lam(r): r.get(col) == some(actual-val) end)
  end
  fun count-normalized(actual-val :: String, predicted-val :: String) -> Number:
    actual = actual-rows(actual-val)
    total = actual.length()
    matched = actual.filter(lam(r): classifier(r) == predicted-val end).length()
    if total == 0: 0.0
    else: num-exact(num-round-to(matched / total, 3))
    end
  end
  matrix-rows = labels.map(lam(lbl :: String):
      lbl-any :: Any = lbl
      contents = L.link({col; lbl-any}, labels.map(lam(pred :: String) -> {String; Any}:
            {"predicted-" + to-string(pred); count-normalized(lbl, pred)}
          end))
      T.raw-row.make(raw-array-from-list(contents))
    end)
  T.table-from-rows
    .make(raw-array-from-list(matrix-rows))
    .rename-column(col, "actual-" + col)
end

MAX-GRAM-SIZE = 7

type NGramTable = Table<{ "n-gram" :: String, count :: Number }>
type AllNGramsTable = Table<{ size :: Number, "n-gram" :: String, count :: Number }>
type StatModelTable = Table<{ "size (n)" :: Number, "given (context)" :: String, "next-word" :: String, "conditional-probability" :: String, probability :: Number }>

fun generate-ngrams(corpus :: String, n :: Number) -> NGramTable block:

  when n > MAX-GRAM-SIZE:
    raise(Err.message-exception("I have been programmed not to make n-grams larger than " + to-string(MAX-GRAM-SIZE)))
  end

  words = string-split-all(massage-string(corpus), " ")
    .filter(is-non-empty-string)

  fun join-words(w-list :: List<String>) -> String:
    for fold(acc from "", w from w-list):
      if acc == "": w else: acc + " " + w end
    end
  end

  fun get-ngrams(w-list :: List<String>) -> List<String>:
    if w-list.length() < n:
      empty
    else:
      current-ngram = join-words(w-list.take(n))
      link(current-ngram, get-ngrams(w-list.rest))
    end
  end

  ngrams = get-ngrams(words)

  init-counts :: SD.StringDict<Number> = [string-dict:]
  counts = for fold(dict from init-counts, ngram from ngrams):
    if dict.has-key(ngram):
      dict.set(ngram, dict.get-value(ngram) + 1)
    else:
      dict.set(ngram, 1)
    end
  end

  keys = counts.keys().to-list()
  T.sort-by-col(
    [T.table-from-columns:
      {"n-gram"; keys},
      {"count"; keys.map({(key): counts.get-value(key)})}],
    "count",
    false)
end

fun n-grams(corpus-str :: String) -> AllNGramsTable:

  word-count = string-split-all(massage-string(corpus-str), " ")
    .filter(is-non-empty-string)
    .length()

  empty-grams :: List<{Number; String; Number}> = empty
  all-grams = for fold(acc from empty-grams, n from L.range(1, num-min(word-count, MAX-GRAM-SIZE) + 1)):
    these-grams = for fold(grams from empty-grams, r from generate-ngrams(corpus-str, n).all-rows()):
      link({n; to-string(r["n-gram"]); check-num(r["count"])}, grams)
    end
    acc + these-grams
  end

  ordered = all-grams.sort-by(
    {(a :: {Number; String; Number}, b :: {Number; String; Number}): (a.{0} < b.{0}) or ((a.{0} == b.{0}) and ((a.{2} > b.{2}) or ((a.{2} == b.{2}) and (a.{1} < b.{1}))))},
    {(a :: {Number; String; Number}, b :: {Number; String; Number}): (a.{0} == b.{0}) and (a.{1} == b.{1})})

  [T.table-from-columns:
    {"size"; ordered.map({(g :: {Number; String; Number}): g.{0}})},
    {"n-gram"; ordered.map({(g :: {Number; String; Number}): g.{1}})},
    {"count"; ordered.map({(g :: {Number; String; Number}): g.{2}})}]
end

fun probability-first(a :: AnyRow, b :: AnyRow) -> Boolean:
  pa = check-num(a["probability"])
  pb = check-num(b["probability"])
  ca = to-string(a["given (context)"])
  cb = to-string(b["given (context)"])
  wa = to-string(a["next-word"])
  wb = to-string(b["next-word"])
  if pa > pb: true
  else if pb > pa: false
  else if ca <> cb: ca < cb
  else: wa < wb
  end
end

fun sort-stat-rows(t :: AnyTable, before :: (AnyRow, AnyRow -> Boolean)) -> StatModelTable:
  sorted = if t.length() == 0:
      empty
    else:
      t.all-rows().sort-by(before, {(a, b): not(before(a, b)) and not(before(b, a))})
    end
  [T.table-from-columns:
    {"size (n)"; sorted.map({(r :: AnyRow): check-num(r["size (n)"])})},
    {"given (context)"; sorted.map({(r :: AnyRow): to-string(r["given (context)"])})},
    {"next-word"; sorted.map({(r :: AnyRow): to-string(r["next-word"])})},
    {"conditional-probability"; sorted.map({(r :: AnyRow): to-string(r["conditional-probability"])})},
    {"probability"; sorted.map({(r :: AnyRow): check-num(r["probability"])})}]
end

fun stat-lang-model(corpus :: String) -> StatModelTable block:

  model = n-grams(corpus)

  fun split-gram(r :: AnyRow) -> {String; String; Number}:
    words = string-split-all(to-string(r["n-gram"]), " ")
    rev = words.reverse()
    {rev.get(0); rev.rest.reverse().join-str(" "); check-num(r["count"])}
  end

  fun tidy-probability(x :: Number) -> Number:
    if num-is-integer(x * 100000): x else: num-round-to(x, 5) end
  end

  parts = model.all-rows().map(split-gram)

  init-totals :: SD.StringDict<Number> = [string-dict:]
  totals = for fold(d from init-totals, p from parts):
    follows = p.{1}
    d.set(follows, d.get(follows).or-else(0) + p.{2})
  end

  rows = for map(p from parts):
    word = p.{0}
    follows = p.{1}
    size = if follows == "": 0 else: string-split-all(follows, " ").length() end
    cond = if follows == "": "P(" + word + ")"
      else: "P(" + word + " | " + follows + ")"
      end
    [T.raw-row:
      {"size (n)"; size},
      {"given (context)"; follows},
      {"next-word"; word},
      {"conditional-probability"; cond},
      {"probability"; tidy-probability(p.{2} / totals.get-value(follows))}]
  end

  sort-stat-rows(
    T.table-from-rows.make(raw-array-from-list(rows)),
    {(a :: AnyRow, b :: AnyRow): if check-num(a["size (n)"]) <> check-num(b["size (n)"]): check-num(a["size (n)"]) < check-num(b["size (n)"]) else: probability-first(a, b) end})
end

fun check-stat-model(model :: AnyTable) -> Nothing block:
  required = [list: "size (n)", "next-word", "given (context)", "probability"]
  cols = model.column-names()
  when not(required.all({(c): cols.member(c)})):
    raise(Err.message-exception("This function only works on a statistical language model (with pre-computed probabilities). Check to make sure you're passing in the right kind of model."))
  end
end

fun max-context-size(model :: AnyTable) -> Number:
  for fold(longest from 0, r from model.all-rows()):
    if to-string(r["given (context)"]) == "": longest
    else: num-max(longest, check-num(r["size (n)"]))
    end
  end
end

fun last-words(str :: String, k :: Number) -> List<String>:
  words = string-split-all(massage-string(str), " ").filter(is-non-empty-string)
  words.reverse().take(num-min(words.length(), k)).reverse()
end

fun completions(model :: AnyTable, input :: String) -> StatModelTable block:

  check-stat-model(model)
  context = last-words(input, max-context-size(model)).join-str(" ")
  sort-stat-rows(model.filter({(r :: AnyRow): to-string(r["given (context)"]) == context}), probability-first)
end

fun suggestions(model :: AnyTable, input :: String) -> StatModelTable block:

  check-stat-model(model)

  fun collect(tokens :: List<String>) -> StatModelTable:
    here = completions(model, tokens.join-str(" "))
    cases (List) tokens:
      | empty => here
      | link(_, rest) => here.stack(collect(rest))
    end
  end

  gathered = collect(last-words(input, max-context-size(model)))

  sort-stat-rows(
    gathered,
    {(a :: AnyRow, b :: AnyRow): if check-num(a["size (n)"]) <> check-num(b["size (n)"]): check-num(a["size (n)"]) > check-num(b["size (n)"]) else: probability-first(a, b) end})
end

fun next-word-probability(model :: AnyTable, first :: String, second :: String) -> Number block:
  check-stat-model(model)
  matching = completions(model, first)
    .filter({(r :: AnyRow): to-string(r["next-word"]) == massage-string(second)})
  if matching.length() == 0:
    0
  else:
    check-num(matching.row-n(0)["probability"])
  end
end

fun check-heat(heat :: Number) -> Nothing block:
  when (heat < 0) or (heat > 100):
    raise(Err.message-exception("heat must be a number between 0 and 100, but it was " + to-string(heat)))
  end
end

fun choose-suggestion(model :: AnyTable, input :: String, heat :: Number) -> String block:

  check-heat(heat)

  ranked = suggestions(model, input)
  if heat == 0:
    to-string(ranked.row-n(0)["next-word"])
  else:
    rows = ranked.all-rows()
    top-size = check-num(rows.first["size (n)"])
    sizes = L.distinct(rows.map({(r :: AnyRow): check-num(r["size (n)"])}))

    fun group-weights(sz :: Number) -> List<{String; Number}>:
      group = rows.filter({(r :: AnyRow): check-num(r["size (n)"]) == sz})
      top-p = check-num(group.first["probability"])
      relative = group.map({(r :: AnyRow): num-expt(num-to-roughnum(check-num(r["probability"]) / top-p), 100 / heat)})
      group-total = relative.foldl({(w, acc): acc + w}, 0)
      level = num-expt(num-to-roughnum(heat / 200), top-size - sz)
      L.map2({(r :: AnyRow, w :: Number) -> {String; Number}: {to-string(r["next-word"]); level * (w / group-total)}}, group, relative)
    end

    empty-pairs :: List<{String; Number}> = empty
    pairs = for fold(acc from empty-pairs, sz from sizes):
      acc + group-weights(sz)
    end
    total = pairs.foldl({(pr :: {String; Number}, acc :: Number): acc + pr.{1}}, 0)
    target = total * (random(1000000) / 1000000)

    fun pick(ps :: List<{String; Number}>, remaining :: Number) -> String:
      if (remaining < ps.first.{1}) or is-empty(ps.rest):
        ps.first.{0}
      else:
        pick(ps.rest, remaining - ps.first.{1})
      end
    end
    pick(pairs, target)
  end
end

fun add-next-word(model :: AnyTable, input :: String, heat :: Number) -> String:
  word = choose-suggestion(model, input, heat)
  if input == "": word else: input + " " + word end
end

fun draw-lines(txt :: String) -> Image:
  fun build-image(str :: String) -> Image:
    overlay(text(str, 20, "black"),
      square(25, "solid", "transparent"))
  end

  words = string-split-all(txt, " ")
  fun build-lines(remaining :: List<String>, current-line :: String) -> List<Image>:
    cases (List) remaining:
      | empty =>
        if current-line == "":
          empty
        else:
          [list: build-image(current-line)]
        end
      | link(word, rest) =>
        candidate =
          if current-line == "": word
          else: current-line + " " + word
          end
        if (current-line == "") or (string-length(candidate) <= 80):
          build-lines(rest, candidate)
        else:
          link(build-image(current-line), build-lines(rest, word))
        end
    end
  end
  above-align-list("left", build-lines(words, ""))
end

fun generate-text(model :: AnyTable, heat :: Number) -> String block:
  check-stat-model(model)
  check-heat(heat)
  reactor:
    init: "",
    to-draw: draw-lines,
    on-tick: lam(i): add-next-word(model, i, heat) end,
    seconds-per-tick: 0.1
  end
    .interact()
    .get-value()
end
