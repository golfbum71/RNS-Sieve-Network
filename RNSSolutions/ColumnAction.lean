/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.ColumnAction.Conclusions

/-!
# Proofs for ColumnAction

Imports claims only, never other nodes' proofs. Proved directly: the
remainder of a product on division by 6 is the remainder of the product of
the two remainders. (`ColumnStructure`'s `columns_multiply` says the same for
numbers written as column entries; this form, by remainders, is the one the
column counts use, and needs nothing from it.)
-/

namespace RNS.ColumnAction

/-- **How a wheel moves the columns**, proved. -/
theorem column_action_holds : column_action := by
  -- Take the multiplier and the number.
  intro p n
  -- Three things to show: remainder 1 keeps the column; remainder 5 sends column 1 to column 5;
  -- remainder 5 sends column 5 to column 1.
  refine ⟨fun hp => ?_, fun hp => ⟨fun hn => ?_, fun hn => ?_⟩⟩
  -- Remainder of a product is the product of the remainders; with remainder 1 that is just the
  -- number's own remainder.
  · rw [Nat.mul_mod, hp, Nat.one_mul, Nat.mod_mod]
  -- Remainder 5 times remainder 1 is 5.
  · rw [Nat.mul_mod, hp, hn]
  -- Remainder 5 times remainder 5 is 25, which leaves 1.
  · rw [Nat.mul_mod, hp, hn]

end RNS.ColumnAction

#print axioms RNS.ColumnAction.column_action_holds
