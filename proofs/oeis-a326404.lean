import OMAStatements.S_oeis_a326404
import Mathlib.Tactic

open OMA.S_oeis_a326404 Finset Filter Topology
open scoped Classical

namespace CircularNeighbors

open scoped Fin.NatCast in
private lemma rotGeometry {n : ℕ} (hn : 3 ≤ n) (x : Fin n) :
    finRotate n x ≠ x ∧ finRotate n (finRotate n x) ≠ x := by
  have : NeZero n := ⟨by omega⟩
  have nonzero (k : ℕ) (hp : 0 < k) (hk : k < n) : Fin.ofNat n k ≠ 0 :=
    fun h => Nat.not_dvd_of_pos_of_lt hp hk (Fin.natCast_eq_zero.mp h)
  constructor
  · intro e
    apply nonzero 1 (by omega) (by omega)
    apply add_left_cancel (a:=x)
    simpa only [add_zero,finRotate_apply] using! e
  · intro e
    apply nonzero 2 (by omega) (by omega)
    apply add_left_cancel (a:=x)
    simpa only [add_zero,finRotate_apply,add_assoc,one_add_one_eq_two] using! e

private lemma geometry {n : ℕ} (hn : 3 ≤ n) {c : Equiv.Perm (Fin n)}
    (hc : c ∈ circles n) (x : Fin n) : c x ≠ x ∧ c (c x) ≠ x := by
  classical
  obtain ⟨σ,_,rfl⟩ := mem_image.mp hc
  obtain ⟨y,rfl⟩ := σ.surjective x
  simpa [relabel] using rotGeometry hn y

private lemma relabel_closed {n : ℕ} (σ : Equiv.Perm (Fin n)) {c : Equiv.Perm (Fin n)}
    (hc : c ∈ circles n) : relabel σ c ∈ circles n := by
  classical
  obtain ⟨t,_,rfl⟩ := mem_image.mp hc
  exact mem_image.mpr ⟨t.trans σ,mem_univ _,rfl⟩

private lemma neighbors {n : ℕ} (hn : 3 ≤ n) {c : Equiv.Perm (Fin n)}
    (hc : c ∈ circles n) (x : Fin n) :
    ((univ.erase x).filter (adjacent c x)).card = 2 := by
  classical
  obtain ⟨h₁,h₂⟩ := geometry hn hc x
  have different : c x ≠ c.symm x := by simpa only [ne_eq,c.eq_symm_apply] using h₂
  suffices (univ.erase x).filter (adjacent c x) = {c x,c.symm x} by
    rw [this]
    simp [different]
  ext y
  simp only [mem_filter,mem_erase,mem_univ,and_true,adjacent,mem_insert,mem_singleton]
  rw [← c.eq_symm_apply (x := x) (y := y)]
  grind [Equiv.apply_symm_apply]

private noncomputable def edgeCount {n : ℕ} (x y : Fin n) : ℕ := by
  classical
  exact ((circles n).filter (fun c => adjacent c x y)).card

-- A permutation fixing x can exchange any two possible neighbors of x.
private lemma exchange {n : ℕ} {x y z : Fin n} (hy : y ≠ x) (hz : z ≠ x) :
    edgeCount x y = edgeCount x z := by
  classical
  let σ := Equiv.swap y z
  have hx : σ x = x := Equiv.swap_apply_of_ne_of_ne hy.symm hz.symm
  have yz : σ y = z := Equiv.swap_apply_left _ _
  apply card_equiv (σ.permCongr)
  intro c
  have closed : c ∈ circles n ↔ relabel σ c ∈ circles n := by
    refine ⟨relabel_closed σ, fun h => ?_⟩
    have inv : relabel σ (relabel σ c) = c := by
      ext i
      simp [relabel,σ]
    exact inv ▸ relabel_closed σ h
  have adj : adjacent (relabel σ c) (σ x) (σ y) ↔ adjacent c x y := by
    simp [adjacent,relabel]
  change c ∈ _ ↔ relabel σ c ∈ _
  simp only [mem_filter, ← closed, ← (by simpa only [hx,yz] using adj :
    adjacent (relabel σ c) x z ↔ adjacent c x y)]

private lemma incidence {n : ℕ} (hn : 3 ≤ n) (x : Fin n) :
    (n-1) * edgeCount x (finRotate n x) = (circles n).card * 2 := by
  classical
  calc
    _ = ∑ _y ∈ univ.erase x, edgeCount x (finRotate n x) := by simp
    _ = ∑ y ∈ univ.erase x, edgeCount x y :=
      sum_congr rfl fun y hy => exchange (rotGeometry hn x).1 (mem_erase.mp hy).1
    _ = ∑ c ∈ circles n, ((univ.erase x).filter (adjacent c x)).card := by
      simp only [edgeCount,card_filter]
      rw [sum_comm]
    _ = ∑ _c ∈ circles n, 2 := sum_congr rfl (fun c hc => neighbors hn hc x)
    _ = _ := by simp

private lemma totals (n : ℕ) :
    (∑ k ∈ range (n+1), entry n k) = (circles n).card ∧
    (∑ k ∈ range (n+1), k*entry n k) = ∑ x : Fin n, edgeCount x (finRotate n x) := by
  classical
  have less (c : Equiv.Perm (Fin n)) : kept c ∈ range (n+1) := by
    simpa [kept, Nat.lt_succ_iff] using card_filter_le univ (fun x => adjacent c x (finRotate n x))
  constructor
  · simpa only [entry] using card_eq_sum_card_fiberwise (s:=circles n) (t:=range (n+1))
        (f:=kept) (fun c _ => less c) |>.symm
  · calc
      (∑ k ∈ range (n+1), k*entry n k) = ∑ c ∈ circles n, kept c := by
        simpa only [entry,id_eq,sum_const,Nat.nsmul_eq_mul,mul_comm] using
          sum_fiberwise_of_maps_to' (s:=circles n) (fun c _ => less c) id
      _ = _ := by
        simp only [kept,edgeCount,card_filter]
        rw [sum_comm]

private lemma exactMean (n : ℕ) (hn : 3 ≤ n) : mean n = 2/((n:ℝ)-1)+2 := by
  classical
  obtain ⟨den,num⟩ := totals n
  have S : (n-1)*(∑ k ∈ range (n+1), k*entry n k) = n*((circles n).card*2) := by
    rw [num,mul_sum]
    simp only [incidence hn]
    simp
  have positive : 0 < (circles n).card :=
    card_pos.mpr ⟨_,mem_image.mpr ⟨Equiv.refl _,mem_univ _,rfl⟩⟩
  have S' := congrArg (fun a : ℕ => (a : ℝ)) S
  push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at S'
  have pn : (0:ℝ) < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<n by omega))
  have pc : (0:ℝ) < (circles n).card := by exact_mod_cast positive
  simp only [mean, ← Nat.cast_sum, den]
  field_simp [pc.ne',pn.ne']
  nlinarith only [S']

end CircularNeighbors

theorem OMA.solution : type_of% @OMA.S_oeis_a326404.main := by
  refine ⟨CircularNeighbors.exactMean,?_⟩
  apply (tendsto_add_atTop_iff_nat 3).mp
  have z := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 2)
  have h := ((tendsto_const_nhds (x:=(2:ℝ))).mul z).add (tendsto_const_nhds (x:=(2:ℝ)))
  simp only [mul_zero,zero_add] at h
  apply h.congr
  intro n
  rw [CircularNeighbors.exactMean _ (by omega)]
  dsimp only [Function.comp_apply]
  push_cast
  ring_nf
