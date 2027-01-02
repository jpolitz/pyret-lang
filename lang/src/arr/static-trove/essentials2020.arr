use static empty-context

provide from _Prel:
  * hiding (PI),
  type *,
  data *
end
provide:
  module lists,
  module sets,
  module option,
  module arrays,
  module error
end

import prelude as _Prel
import lists as lists
import sets as sets
import option as option
import arrays as arrays
import error as error
