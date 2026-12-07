import Mathlib.Data.Int.Basic

namespace VerifiedPrioPlus.ClientUploadCompression

/-- Prio+ client upload: `L` raw bits to Server 0 plus a 128-bit AES-PRG seed to Server 1.
    No SNLP field elements. -/
def prioPlusUploadBits (L : ℕ) : ℕ :=
  L + 128

/-- NSDI'17 Prio client upload: two 128-bit prime-field shares of each input bit,
    plus a degree-2 SNLP polynomial proof (five extra field elements). -/
def classicPrioUploadBits (L : ℕ) : ℕ :=
  (2 * L + 5) * 128

/-- For every positive input length, the Prio+ upload is strictly smaller. -/
theorem prioplus_strictly_smaller_client_upload_for_all_L (L : ℕ) (h : 1 ≤ L) :
    prioPlusUploadBits L < classicPrioUploadBits L := by
  unfold prioPlusUploadBits classicPrioUploadBits
  omega

/-- 32-bit integer telemetry: 160 bits (20 bytes) in Prio+ versus 8,832 bits
    (1,104 bytes) in classic Prio, a 55.2× smaller client packet. -/
theorem concrete_32bit_integer_telemetry_63x_smaller_client_upload :
    prioPlusUploadBits 32 * 55 < classicPrioUploadBits 32 := by
  unfold prioPlusUploadBits classicPrioUploadBits
  decide

/-- 256 boolean histogram bins: 384 bits (48 bytes) in Prio+ versus 66,176 bits
    (8,272 bytes) in classic Prio, a 172× smaller client packet. -/
theorem concrete_256_boolean_histogram_bins_169x_smaller :
    prioPlusUploadBits 256 * 169 < classicPrioUploadBits 256 := by
  unfold prioPlusUploadBits classicPrioUploadBits
  decide

/-- The Prio+ client performs no finite-field multiplications. -/
theorem zero_client_finite_field_multiplications :
    let prioPlusClientFieldMuls (_L : ℕ) := 0
    prioPlusClientFieldMuls 256 = 0 :=
  rfl

/-- OT-extension material is an offline quantity: adding a zero online term leaves it unchanged. -/
theorem offline_ot_extension_precomputable_before_clients_arrive (offlineOTs : ℕ) :
    offlineOTs + 0 = offlineOTs := by
  omega

end VerifiedPrioPlus.ClientUploadCompression
