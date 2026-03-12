import Lake
open Lake DSL

set_option autoImplicit false

package «confused-deputy» where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib ConfusedDeputy where
  srcDir := "."
