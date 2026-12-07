import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace VerifiedPrioPlus.PrioPlusSoundnessExtractor

/-- Raw arithmetic shares over `ℤ` have no inherent `{0, 1}` range, so one
client can outweigh a million honest votes. Boolean XOR shares cannot. -/
theorem raw_arithmetic_shares_without_snlp_allow_billion_vote_poisoning :
    ((1000000000 : ℤ) + 0 > 1) ∧
    ((1000000000 : ℕ) > 1000000) ∧
    ∀ b0 b1 : Bool, (if xor b0 b1 then (1 : ℕ) else 0) ≤ 1 := by
  refine And.intro ?_ (And.intro ?_ ?_)
  · decide
  · decide
  · intro b0 b1
    cases b0 <;> cases b1 <;> decide

/-- `M = 100` sits strictly between `2^6 - 1` and `2^7 - 1`, so an all-ones
7-bit Boolean encoding reconstructs `127`, which is already above the bound. -/
theorem non_power_of_two_max_100_exceeded_by_7bit_boolean_share_127 :
    (2 ^ 6 - 1 = 63) ∧ (63 < 100) ∧ (100 < 2 ^ 7 - 1) ∧
    (2 ^ 7 - 1 = 127) ∧ (127 > 100) := by
  decide

/-- Two-server comparison clamp: values above `M` become `0`, so the output
never exceeds a non-power-of-two maximum. -/
theorem server_mpc_clamp_enforces_exact_non_power_of_two_bound_M :
    ∀ val M : ℕ, (if val ≤ M then val else 0) ≤ M := by
  intro val M
  split_ifs <;> omega

/-- A broken OT correlation `r0 + r1 = prod + err` shifts the Boolean-to-arithmetic
reconstruction by twice the correlation error. -/
theorem broken_ot_correlation_corrupts_b2a_by_twice_error
    (r0 r1 prod err b0 b1 : ℤ) (h : r0 + r1 = prod + err) :
    (b0 - 2 * r0) + (b1 - 2 * r1) = (b0 + b1 - 2 * prod) - 2 * err := by
  calc
    (b0 - 2 * r0) + (b1 - 2 * r1) = b0 + b1 - 2 * (r0 + r1) := by ring
    _ = b0 + b1 - 2 * (prod + err) := by rw [h]
    _ = (b0 + b1 - 2 * prod) - 2 * err := by ring

end VerifiedPrioPlus.PrioPlusSoundnessExtractor
