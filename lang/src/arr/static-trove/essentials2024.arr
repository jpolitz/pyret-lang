use static empty-context

provide from _Prel: * hiding (PI), type *, data *, module * end
provide from _Lists: * hiding (set, index, _raw-array-to-list-lit) end
provide from _Img: * hiding (translate), type *, data * end
provide from _Consts: * hiding (PI), type *, data * end
provide:
  *,
  type *,
  data *
end

import prelude as _Prel
import lists as _Lists
import image-typed as _Img
import constants as _Consts
include from _Prel: *, type *, data * end
include from _Img: *, type *, data * end
include from _Consts: * hiding (PI), type *, data * end

shadow PI :: Number = ~3.141592653589793

shadow translate = put-image
