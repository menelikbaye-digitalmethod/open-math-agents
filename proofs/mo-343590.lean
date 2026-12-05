import OMAStatements.S_mo_343590
import Mathlib

open OMA.S_mo_343590

namespace OMA.P343590

lemma div12 : ∀ n ∈ Finset.Icc 1 12, ∀ k ∈ Finset.Icc 1 n, n ∣ n.choose k * n.choose (k - 1) := by
  decide +kernel

lemma sum12 : ∀ n ∈ Finset.Icc 1 12,
    ∑ k ∈ Finset.Icc 1 n, (n.choose k * n.choose (k - 1)) / n = (2 * n).choose n / (n + 1) := by
  decide +kernel

end OMA.P343590

theorem OMA.solution : type_of% @OMA.S_mo_343590.main := by
  refine ⟨?_, OMA.P343590.div12, ?_⟩
  · intro n
    rw [catalan_eq_centralBinom_div, Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom n)]
    rfl
  · intro n hn
    rw [OMA.P343590.sum12 n hn, catalan_eq_centralBinom_div]
    rfl
