import OMAReductions.R_OeisA109909_conjecture_R1
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic

-- Credit: @git-xuan
namespace OMA.R_OeisA109909_conjecture_R1_H2_R1
open Finset
open scoped Classical

/-- Small-index prime witnesses on the finite initial segment. -/
def H1 : Prop :=
  ∀ n : ℕ, 2000<n → n<262144 → ∃ k ∈ Icc 1 276, Nat.Prime (k*(n-k)-1)

/-- Count prime powers after deleting the square, cube, fifth-power and seventh-power
residues. The right side depends only on the absolute size bound for the values. -/
def H2 : Prop :=
  ∀ n : ℕ, 262144 ≤ n →
    let V := ((Ico 1 n).image (fun k => k*(n-k)-1)).filter (fun x =>
      IsPrimePow x ∧ ∀ t : ℕ, x%4 ≠ t^2%4 ∧ x%7 ≠ t^3%7 ∧ x%11 ≠ t^5%11 ∧ x%29 ≠ t^7%29)
    (∑ r ∈ (Icc 11 (Nat.log 2 (n*n))).filter Nat.Prime, (Nat.nthRoot r (n*n)-1)) < V.card

theorem high_power_cover {x X : ℕ} (hx : x≤X) (pp : IsPrimePow x) (notp : ¬x.Prime)
    (keep : ∀ t : ℕ, x%4 ≠ t^2%4 ∧ x%7 ≠ t^3%7 ∧ x%11 ≠ t^5%11 ∧ x%29 ≠ t^7%29) :
    x ∈ ((Icc 11 (Nat.log 2 X)).filter Nat.Prime).biUnion
      (fun r => (Icc 2 (Nat.nthRoot r X)).image (fun b => b^r)) := by
  obtain ⟨k,hlog,hk,p,_,he,hp⟩ := (isPrimePow_nat_iff_bounded_log x).mp pp
  have nk : k≠1 := by rintro rfl; exact notp (by simpa [he] using hp)
  let r := k.minFac
  have rp : r.Prime := Nat.minFac_prime nk
  have rk : r≤k := Nat.le_of_dvd hk (Nat.minFac_dvd k)
  obtain ⟨j,hj⟩ := Nat.minFac_dvd k
  have er : x=(p^j)^r := by rw [←pow_mul,Nat.mul_comm j r]; exact he.trans (by rw [hj])
  have jr : 0<j := by
    by_contra! h
    have : j=0 := by omega
    simp [this] at hj
    omega
  have b2 : 2≤p^j := hp.two_le.trans (Nat.le_pow jr)
  have hr : 11≤r := by
    by_contra! small
    have nexp : ∀ d, r=d → x=(p^j)^d := fun _ hd => hd ▸ er
    have h := keep (p^j)
    have h2 : r≠2 := fun h2 => h.1 (congrArg (·%4) (nexp _ h2))
    have h3 : r≠3 := fun h3 => h.2.1 (congrArg (·%7) (nexp _ h3))
    have h5 : r≠5 := fun h5 => h.2.2.1 (congrArg (·%11) (nexp _ h5))
    have h7 : r≠7 := fun h7 => h.2.2.2 (congrArg (·%29) (nexp _ h7))
    have finite : ∀ i : Fin 11, i.val.Prime → i.val=2 ∨ i.val=3 ∨ i.val=5 ∨ i.val=7 := by decide
    rcases finite ⟨r,small⟩ rp with hh|hh|hh|hh <;> contradiction
  apply mem_biUnion.mpr
  refine ⟨r,mem_filter.mpr ⟨mem_Icc.mpr ⟨hr,rk.trans (hlog.trans (Nat.log_mono_right hx))⟩,rp⟩,?_⟩
  exact mem_image.mpr ⟨p^j,mem_Icc.mpr ⟨b2,(Nat.le_nthRoot_iff rp.ne_zero).mpr (er ▸ hx)⟩,er.symm⟩

theorem main : H1 → H2 → OMA.R_OeisA109909_conjecture_R1.H2 := by
  classical
  intro h1 h2 n hn
  change 0 < (((Ico 1 n).image (fun k => k*(n-k)-1)).filter Nat.Prime).card
  apply Finset.card_pos.mpr
  by_cases cutoff : n<262144
  · obtain ⟨k,hk,hp⟩ := h1 n hn cutoff
    have hh := mem_Icc.mp hk
    exact ⟨_,mem_filter.mpr ⟨mem_image.mpr ⟨k,mem_Ico.mpr ⟨hh.1,by omega⟩,rfl⟩,hp⟩⟩
  let W := (Ico 1 n).image (fun k => k*(n-k)-1)
  let V := W.filter (fun x => IsPrimePow x ∧ ∀ t : ℕ,
    x%4 ≠ t^2%4 ∧ x%7 ≠ t^3%7 ∧ x%11 ≠ t^5%11 ∧ x%29 ≠ t^7%29)
  let R := (Icc 11 (Nat.log 2 (n*n))).filter Nat.Prime
  let P := fun r => (Icc 2 (Nat.nthRoot r (n*n))).image (fun b => b^r)
  have many : (∑ r ∈ R, (Nat.nthRoot r (n*n)-1)) < V.card := h2 n (by omega)
  by_contra absent
  have cover : V ⊆ R.biUnion P := by
    intro x h
    obtain ⟨hx,pp,good⟩ := mem_filter.mp h
    have no : ¬x.Prime := fun hp => absent ⟨x,mem_filter.mpr ⟨hx,hp⟩⟩
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    have hbound : k*(n-k)-1 ≤ n*n := (Nat.sub_le _ _).trans
      (Nat.mul_le_mul (mem_Ico.mp hk).2.le (Nat.sub_le _ _))
    exact high_power_cover hbound pp no good
  have loss : V.card ≤ ∑ r ∈ R, (Nat.nthRoot r (n*n)-1) := by
    calc V.card ≤ (R.biUnion P).card := card_le_card cover
         _ ≤ ∑ r ∈ R, (P r).card := card_biUnion_le
         _ ≤ _ := by
           apply sum_le_sum
           intro r _
           have h : (P r).card ≤ (Icc 2 (Nat.nthRoot r (n*n))).card := card_image_le
           rw [Nat.card_Icc] at h
           omega
  omega

end OMA.R_OeisA109909_conjecture_R1_H2_R1
