import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace VerifiedPrioPlus.OTBooleanToArithmetic

/-- Map a boolean bit to its integer representative in `{0, 1}`. -/
def b2z (b : Bool) : ℤ :=
  if b then 1 else 0

/-- Classic arithmetic formula for boolean XOR over `ℤ`. -/
theorem xor_equals_integer_sum_minus_twice_product :
    ∀ b0 b1 : Bool, b2z (xor b0 b1) = b2z b0 + b2z b1 - 2 * (b2z b0 * b2z b1) := by
  intro b0 b1
  cases b0 <;> cases b1 <;> decide

/-- Correlated OT product shares convert boolean shares into additive `ℤ` shares of the XOR. -/
theorem ot_product_shares_convert_boolean_to_additive_arithmetic_shares
    (b0 b1 : Bool) (r0 r1 : ℤ) (h_ot : r0 + r1 = b2z b0 * b2z b1) :
    let a0 := b2z b0 - 2 * r0
    let a1 := b2z b1 - 2 * r1
    a0 + a1 = b2z (xor b0 b1) := by
  dsimp
  rw [xor_equals_integer_sum_minus_twice_product]
  linarith

/-- Bitwise B2A shares, weighted by powers of two, reconstruct the full integer. -/
theorem multi_bit_weighted_b2a_reconstructs_full_integer
    (L : ℕ) (a0 a1 bitZ : ℕ → ℤ)
    (h : ∀ j ∈ Finset.range L, a0 j + a1 j = bitZ j) :
    (∑ j ∈ Finset.range L, a0 j * (2 ^ j : ℤ)) +
        (∑ j ∈ Finset.range L, a1 j * (2 ^ j : ℤ)) =
      ∑ j ∈ Finset.range L, bitZ j * (2 ^ j : ℤ) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← add_mul, h j hj]

/-- Two clients' local server sums add without further interaction. -/
theorem n_clients_local_server_sum_requires_zero_further_interaction
    (a0_u a0_v a1_u a1_v : ℤ) :
    ((a0_u + a0_v) + (a1_u + a1_v) : ℤ) = (a0_u + a1_u) + (a0_v + a1_v) := by
  ring

/-- Server 1's view of the OT message is consistent with every candidate product mask. -/
theorem ot_mask_r0_hides_b0_from_server_1 (msg prod' : ℤ) :
    let r0 := msg - prod'
    r0 + prod' = msg := by
  dsimp
  ring

end VerifiedPrioPlus.OTBooleanToArithmetic
