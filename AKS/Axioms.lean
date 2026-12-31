/-
  # Top-Level Axiom Checks

  Compile-time assertions that the main theorems of `AKS/Seiferas.lean` are sorry-free.
  Not a `module` file because `#print axioms` is forbidden inside `module`.
-/

import AKS.Seiferas
import AKS.Uniform.Top

/-- info: 'network' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms network
/-- info: 'network_sorts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms network_sorts
/-- info: 'network_depth_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms network_depth_le
/-- info: 'network_size_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms network_size_le

/-! **Uniformity** (`AKS/Uniform/Top.lean`): the assumption `Cramer5Mod8` (and, for the
witnesses, `PrimalityProg`) is a hypothesis of the statements, not an axiom. -/

/-- info: 'Uniform.aksCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Uniform.aksCore

/-- info: 'Uniform.topFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Uniform.topFamily
/-- info: 'Uniform.topLayered_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Uniform.topLayered_equiv
/-- info: 'Uniform.topLayered_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Uniform.topLayered_length_le
/-- info: 'network_isUniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms network_isUniform
