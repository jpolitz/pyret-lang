use static empty-context

provide from _Glob: *, type * end
provide from _Opt: *, type *, data * end
provide from _Lists:
  list,
  is-List,
  is-empty,
  is-link,
  empty,
  link,
  range,
  range-by,
  repeat,
  filter,
  partition,
  split-at,
  any,
  find,
  map,
  map2,
  map3,
  map4,
  map_n,
  map2_n,
  map3_n,
  map4_n,
  each,
  each2,
  each3,
  each4,
  each_n,
  each2_n,
  each3_n,
  each4_n,
  fold,
  fold2,
  fold3,
  fold4,
  num-random,
  num-random-seed,
  random,
  type List,
  data List
end
provide from _Arrs: *, type *, data * end
provide:
  *,
  type *,
  data *,
  module _Lists as lists,
  module _Opt as option,
  module _Eith as either,
  module _Arrs as arrays,
  module _Sets as sets,
  module _EQ as equality,
  module _Err as error
end

import global as _Glob
import option as _Opt
import either as _Eith
import lists as _Lists
import arrays as _Arrs
import sets as _Sets
import equality as _EQ
import error as _Err
import constants as _Consts

PI = _Consts.PI

type Set<A> = _Sets.Set<A>
set = _Sets.set
list-set = _Sets.list-set
tree-set = _Sets.tree-set
empty-set = _Sets.empty-set
empty-list-set = _Sets.empty-list-set
empty-tree-set = _Sets.empty-tree-set
list-to-set = _Sets.list-to-set
list-to-list-set = _Sets.list-to-list-set
list-to-tree-set = _Sets.list-to-tree-set
is-set = _Sets.is-set
