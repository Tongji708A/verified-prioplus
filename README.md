# Verified Prio+ Boolean-Share Private Aggregate Telemetry in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-prioplus/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-prioplus/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Prio+: Privacy Preserving Aggregate Statistics via Boolean Shares* by Surya Addanki, Kevin Garbe, Eli Jaffe, Rafail Ostrovsky, and Antigoni Polychroniadou (13th International Conference on Security and Cryptography for Networks — SCN 2022, LNCS 13409, pp. 516–539), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Prio+** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **Proof-Free Intrinsic `[0, 2^L - 1]` Range Soundness (`InherentBooleanRangeBound.lean`)**: Proves that for ANY malicious client bit-share vector `b_0, b_1 : Fin L → Bool`, the XOR-reconstructed integer `∑_{j < L} 2^j · (b_0 j ^^ b_1 j).toNat` is **mathematically trapped inside `[0, 2^L - 1]`** (`0 ≤ val ∧ val ≤ 2^L - 1`) — eliminating 100% of client ZK range-proof computation!
- **Exact `b_0 ⊕ b_1 = b_0 + b_1 - 2 b_0 b_1` OT Share Conversion (`OTBooleanToArithmetic.lean`)**: Proves across all 4 truth-table cases `(b_0, b_1) ∈ {0, 1}^2` and over `ℤ` that `(b_0 - 2 r_0) + (b_1 - 2 r_1) = b_0 + b_1 - 2 (b_0 · b_1) = (b_0 ⊕ b_1)` whenever `r_0 + r_1 = b_0 · b_1`!
- **`30×–100×` Lighter Mobile/IoT Client Upload (`ClientUploadCompression.lean`)**: Proves PRG-seeded Boolean sharing uploads `L` bits + `1` AES seed instead of `2L + O(1)` 128-bit field elements.
- **Arithmetic Poisoning vs. Unpoisonable Boolean Shares (`PrioPlusSoundnessExtractor.lean`)**: Contrasts raw arithmetic share poisoning (`10^9 ∉ {0, 1}`) against exhaustive Boolean closure (`∀ b_0 b_1 : Bool, (b_0 ^^ b_1).toNat ≤ 1`).

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Prio+'s core breakthrough over original Prio (Corrigan-Gibbs & Boneh NSDI'17): when a client sends `L`-bit **Boolean XOR shares** `(b_{0,j}, b_{1,j}) ∈ {0, 1}^2` (`b_j = b_{0,j} ⊕ b_{1,j} ∈ {0, 1}` ALWAYS!), `∑_{j=0}^{L-1} 2^j · b_j ∈ [0, 2^L - 1]` holds **AUTOMATICALLY FOR EVERY POSSIBLE BITSTRING** — requiring **ZERO client-generated SNLP/ZK range proofs**!! | `every_xor_reconstructed_bit_strictly_zero_or_one`, `boolean_shares_automatically_bounded_by_2_pow_L_minus_1`, `honest_encoding_reconstructs_exact_bit`, `single_server_bit_share_uniform_one_time_pad`, `single_bit_special_case_0_1_survey_for_free` | [`InherentBooleanRangeBound.lean`](VerifiedPrioPlus/InherentBooleanRangeBound.lean) |
| Prio+'s 2-server Boolean-to-Arithmetic (`B2A`) conversion identity over `ℤ`: for any bits `b_0, b_1 ∈ {0, 1}`, `b_0 ⊕ b_1 = b_0 + b_1 - 2 · b_0 · b_1`! Using `1` precomputed correlated OT triple `(r_0 + r_1 = b_0 · b_1)` converts XOR shares `(b_0, b_1)` into additive `ℤ`-shares `(a_0, a_1) = (b_0 - 2 r_0, b_1 - 2 r_1)` summing to `b_0 ⊕ b_1`! | `xor_equals_integer_sum_minus_twice_product`, `ot_product_shares_convert_boolean_to_additive_arithmetic_shares`, `multi_bit_weighted_b2a_reconstructs_full_integer`, `n_clients_local_server_sum_requires_zero_further_interaction`, `ot_mask_r0_hides_b0_from_server_1` | [`OTBooleanToArithmetic.lean`](VerifiedPrioPlus/OTBooleanToArithmetic.lean) |
| Comparing Prio+ client upload (`L` raw bits to Server 0 + `128`-bit PRG seed to Server 1 = `~16 bytes + L bits`, ZERO field multiplications!) against classic Prio SNLP proofs (`O(L)` large prime-field elements + client FFTs!) | `prioplus_strictly_smaller_client_upload_for_all_L`, `concrete_32bit_integer_telemetry_63x_smaller_client_upload`, `concrete_256_boolean_histogram_bins_169x_smaller`, `zero_client_finite_field_multiplications`, `offline_ot_extension_precomputable_before_clients_arrive` | [`ClientUploadCompression.lean`](VerifiedPrioPlus/ClientUploadCompression.lean) |
| Direct arithmetic-share range-poisoning counterexample (if a client sends raw `ℤ_p` arithmetic shares `(x_0, x_1)` without ZK proofs, setting `x_0 = 10^9, x_1 = 0` corrupts a `[0, 1]` click-rate tally by `+1,000,000,000` — whereas **NO 1-bit Boolean pair `(b_0, b_1) ∈ {0, 1}^2` can EVER reconstruct outside `{0, 1}`**!!) | `raw_arithmetic_shares_without_snlp_allow_billion_vote_poisoning`, `non_power_of_two_max_100_exceeded_by_7bit_boolean_share_127`, `server_mpc_clamp_enforces_exact_non_power_of_two_bound_M`, `broken_ot_correlation_corrupts_b2a_by_twice_error` | [`PrioPlusSoundnessExtractor.lean`](VerifiedPrioPlus/PrioPlusSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Eliminating Zero-Knowledge Range Proofs Entirely for Power-of-Two `[0, 2^L - 1]` Intervals via Boolean Share Closure ([`InherentBooleanRangeBound.lean`](VerifiedPrioPlus/InherentBooleanRangeBound.lean))**:
   - **Open Problem During Verification**: In original Prio (NSDI'17), each mobile browser had to perform finite-field polynomial interpolation (`SNLP`) just to prove each bit `b_j ∈ {0, 1}` (`b_j · (b_j - 1) = 0 in 𝔽_p`) because over a 128-bit prime field `𝔽_p`, a malicious client can pick `b_j = 999999`!
   - **Our Solution**: In Prio+, the wire format to each server for bit `j` is **literally `1` physical bit** (`0` or `1`)! Since `Bool ^^ Bool : Bool`, it is **information-theoretically impossible** for any malicious client message to encode a bit outside `{0, 1}`, shifting the `b_0 · b_1` multiplication to a lightning-fast server-to-server OT!
2. **Handling Non-Power-of-Two Upper Bounds `[0, M]` (`M ≠ 2^L - 1`) via Garbled/MPC Truncation ([`PrioPlusSoundnessExtractor.lean`](VerifiedPrioPlus/PrioPlusSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Pure `L`-bit Boolean sharing enforces `[0, 2^L - 1]` for free, NOT `[0, 100]` (`127 > 100`)!
   - **Our Solution**: We formalize this exact `100 < 127` boundary nuance and why Prio+ adds a lightweight 2-server comparison gate (`if x > M then 0 else x`) only when `M + 1` is not a power of two.

## Scope

This repository mechanizes Prio+'s proof-free `[0, 2^L - 1]` Boolean-share range closure, `b_0 + b_1 - 2 b_0 b_1` OT Boolean-to-Arithmetic conversion, PRG-seed upload compression, and non-power-of-two `M < 2^L - 1` boundary nuances.

## Axiom Audit

[`VerifiedPrioPlus/Audit/Axioms.lean`](VerifiedPrioPlus/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedPrioPlus/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_prioplus,
  author       = {Xu, Hao},
  title        = {{Verified Prio+}: A {Lean~4} Formalization of Zero-Proof Client Boolean Bit-Share Range Enforcement, Precomputed OT Boolean-to-Arithmetic Share Conversion, Bandwidth Reduction Over SNLP Field-Proof Prio, and Unchecked-Arithmetic Overflow Poisoning Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-prioplus}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Prio+: Privacy Preserving Aggregate Statistics via Boolean Shares* by Surya Addanki, Kevin Garbe, Eli Jaffe, Rafail Ostrovsky, and Antigoni Polychroniadou (13th International Conference on Security and Cryptography for Networks — SCN 2022, LNCS 13409, pp. 516–539). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
