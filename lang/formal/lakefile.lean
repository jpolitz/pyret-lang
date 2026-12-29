import Lake
open Lake DSL

package «static-pyret» where
  version := v!"0.2.0"

@[default_target]
lean_lib «StaticPyret» where
  roots := #[`StaticPyret]

lean_lib «StaticPyretVerify» where
  roots := #[`StaticPyretVerify]

@[default_target]
lean_exe «sp-cli» where
  root := `Main
