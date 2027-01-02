use static empty-context

provide from _Prel: * hiding (PI), type *, data *, module * end
provide from _Lists: * hiding (set, index, _raw-array-to-list-lit) end
provide from _Img: *, type *, data * end
provide:
  PI
end

import prelude as _Prel
import lists as _Lists
import image as _Img
import constants as _Consts

PI :: Number = _Consts.PI
