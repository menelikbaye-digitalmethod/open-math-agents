import OMAStatements.S_mo_402045
import Mathlib
open OMA.S_mo_402045
open scoped BigOperators ENNReal NNReal
private theorem kills (G : Type*) [Group G] [Fintype G] : proj G (total G) = 0 := by
  have h : Rel G (total G) 0 := ⟨rfl,rfl⟩
  simpa [proj] using RingQuot.mkAlgHom_rel ℂ h
private theorem e_one (G : Type*) [Group G] [Fintype G] : basisElt G (1:G) = 1 := by rfl
private theorem scalarBound {B : Type*} [Ring B] [Algebra ℂ B] (c : ℂ) : spectralRadius ℂ (algebraMap ℂ B c) ≤ ENNReal.ofReal ‖c‖ := by
  apply iSup_le
  intro z
  apply iSup_le
  intro hz
  have h : z = c := by
    by_contra hn
    exact (spectrum.mem_iff.mp hz) (by rw [← map_sub]; exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn)).map (algebraMap ℂ B))
  subst z
  simp
theorem OMA.solution : type_of% @OMA.S_mo_402045.main := by
  classical
  intro G _ _ n hn
  let d := Fintype.card G
  have hd : 0 < d := Fintype.card_pos
  let U := (Finset.univ : Finset G).val
  have hc : U.card = d := rfl
  have hs : (U.map (basisElt G)).sum = total G := rfl
  constructor
  · intro h
    change d ≤ n at h
    let a : ℝ≥0 := (d : ℝ≥0)⁻¹
    let s := U.map (fun g => (a,g)) + Multiset.replicate (n-d) ((0:ℝ≥0),(1:G))
    apply le_antisymm _ bot_le
    apply sInf_le
    refine ⟨s, ?_, ?_, ?_⟩
    · simp [s,hc]; omega
    · simp [s,Multiset.map_map,Multiset.map_const',hc,a,nsmul_eq_mul,hd.ne']
    · have ht : (U.map (fun g => (a : ℂ) • basisElt G g)).sum = (a : ℂ) • total G := by
        change (∑ g, (a : ℂ) • basisElt G g) = _
        rw [total,Finset.smul_sum]
      have hz : proj G ((U.map (fun g => (a : ℂ) • basisElt G g)).sum) = 0 := by rw [ht,map_smul,kills,smul_zero]
      simpa [s,Multiset.map_map] using congrArg (spectralRadius ℂ) hz.symm
  · let q := n / d
    let r := n % d
    let s := q • U + Multiset.replicate r (1:G)
    have hc' : s.card = n := by simpa [s, hc, q, r,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div n d
    have ht : proj G ((s.map (basisElt G)).sum) = (r : Q G) := by
      simp [s,Multiset.map_nsmul,Multiset.sum_nsmul,hs,kills,e_one]
    calc
      equalWt G n ≤ spectralRadius ℂ ((n : ℂ)⁻¹ • proj G ((s.map (basisElt G)).sum)) := sInf_le ⟨s,hc',rfl⟩
      _ ≤ _ := by
        rw [ht]
        have he : (n : ℂ)⁻¹ • (r : Q G) = algebraMap ℂ (Q G) ((r : ℂ) / n) := by
          simp [Algebra.smul_def,div_eq_inv_mul]
        rw [he]
        simpa [r,d] using scalarBound (B:=Q G) ((r : ℂ) / n)
