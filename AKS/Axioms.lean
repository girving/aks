/-
  # Top-Level Axiom Checks

  Compile-time assertions that the main theorems of `AKS/Seiferas.lean` are sorry-free.
  Not a `module` file because `#print axioms` is forbidden inside `module`.
-/

import AKS.Seiferas

/-- info: 'network' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms network
/-- info: 'network_sorts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms network_sorts
/-- info: 'network_depth_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms network_depth_le
/-- info: 'network_size_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms network_size_le
