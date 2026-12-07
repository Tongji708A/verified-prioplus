import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace VerifiedPrioPlus.InherentBooleanRangeBound

/-- Reconstructed bit from a pair of boolean shares. -/
def bitVal (b0 b1 : Bool) : ℕ :=
  if xor b0 b1 then 1 else 0

/-- Reconstructed `L`-bit integer from boolean shares sent to the two servers. -/
def reconUint (L : ℕ) (b0 b1 : ℕ → Bool) : ℕ :=
  ∑ j ∈ Finset.range L, (bitVal (b0 j) (b1 j)) * 2 ^ j

theorem every_xor_reconstructed_bit_strictly_zero_or_one :
    ∀ x y : Bool, bitVal x y ≤ 1 := by
  intro x y
  unfold bitVal
  cases x <;> cases y <;> decide

theorem boolean_shares_automatically_bounded_by_2_pow_L_minus_1 :
    ∀ (L : ℕ) (b0 b1 : ℕ → Bool), reconUint L b0 b1 + 1 ≤ 2 ^ L := by
  intro L
  induction L with
  | zero =>
    intro b0 b1
    unfold reconUint
    simp
  | succ L ih =>
    intro b0 b1
    have htail := ih b0 b1
    unfold reconUint at *
    rw [Finset.sum_range_succ]
    have hbit : bitVal (b0 L) (b1 L) ≤ 1 :=
      every_xor_reconstructed_bit_strictly_zero_or_one _ _
    have hpow : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by ring
    have hmul : bitVal (b0 L) (b1 L) * 2 ^ L ≤ 2 ^ L := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hbit with h0 | h1
      · simp [h0]
      · simp [h1]
    nlinarith

theorem honest_encoding_reconstructs_exact_bit :
    ∀ (bit r : Bool), xor (xor bit r) r = bit := by
  intro bit r
  cases bit <;> cases r <;> rfl

theorem single_server_bit_share_uniform_one_time_pad :
    ∀ (obs target : Bool), xor target (xor target obs) = obs := by
  intro obs target
  cases obs <;> cases target <;> rfl

theorem single_bit_special_case_0_1_survey_for_free :
    ∀ b0 b1 : Bool, reconUint 1 (fun _ => b0) (fun _ => b1) ≤ 1 := by
  intro b0 b1
  have h := boolean_shares_automatically_bounded_by_2_pow_L_minus_1 1 (fun _ => b0) (fun _ => b1)
  omega

end VerifiedPrioPlus.InherentBooleanRangeBound
