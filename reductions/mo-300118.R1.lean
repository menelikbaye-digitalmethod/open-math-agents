import OMAStatements.S_mo_300118

namespace OMA.R_mo_300118_R1

open OMA.S_mo_300118

/-- Components using expanding maps alone, after discarding noncoprime coefficients. -/
def H1 : Prop := ∀ S : Finset (ℕ × ℕ),
  (∀ ab ∈ S, 1 < ab.1 ∧ 0 < ab.2 ∧ ab.1.Coprime ab.2) →
  ∀ p : {p : ℕ // p.Prime}, {q | (affineGraph S).Reachable p q}.Finite

/-- A walk from a given prime needs only boundedly many blocks. Within each block
all edges may be traversed in either direction, using translations only or expansions only. -/
def H2 : Prop := ∀ S : Finset (ℕ × ℕ),
  (∀ ab ∈ S, 0 < ab.1 ∧ 0 < ab.2 ∧ ab.1.Coprime ab.2) →
  let A := S.filter (fun ab => ab.1 = 1)
  let E := S.filter (fun ab => 1 < ab.1)
  ∀ p : {p : ℕ // p.Prime}, ∃ k : ℕ,
    {q | (affineGraph S).Reachable p q} ⊆
      (fun U : Set {p : ℕ // p.Prime} => ⋃ v ∈ U,
        {w | (affineGraph A).Reachable v w} ∪ {w | (affineGraph E).Reachable v w})^[k] {p}

lemma remove_non_coprime (S : Finset (ℕ × ℕ)) (h : ∀ ab ∈ S, 0 < ab.1 ∧ 0 < ab.2) :
    affineGraph S = affineGraph (S.filter fun ab => ab.1.Coprime ab.2) := by
  have step (x y : {p : ℕ // p.Prime}) :
      (∃ ab ∈ S, ab.1*x.val+ab.2=y.val) ↔
      ∃ ab ∈ S.filter (fun ab => ab.1.Coprime ab.2), ab.1*x.val+ab.2=y.val := by
    constructor
    · rintro ⟨⟨a,b⟩,mem,eq⟩
      obtain ⟨ha,hb⟩ := h (a,b) mem
      change a*x.val+b=y.val at eq
      have div : a.gcd b ∣ y.val := eq ▸ dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) _) (Nat.gcd_dvd_right a b)
      have small := Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)
      have big : a < y.val := by
        have hax := Nat.mul_le_mul_left a x.property.one_le
        change 0 < b at hb
        simp only [mul_one] at hax
        omega
      exact ⟨(a,b),Finset.mem_filter.mpr ⟨mem,((Nat.dvd_prime y.property).mp div).resolve_right (by omega)⟩,eq⟩
    · rintro ⟨ab,mem,eq⟩
      exact ⟨ab,(Finset.mem_filter.mp mem).1,eq⟩
  apply SimpleGraph.ext
  funext x y
  apply propext
  simp only [affineGraph,SimpleGraph.fromRel_adj,← step]

lemma translation_finite (S : Finset (ℕ × ℕ)) (ones : ∀ ab ∈ S, ab.1 = 1)
    (p : {p : ℕ // p.Prime}) : {q | (affineGraph S).Reachable p q}.Finite := by
  let B := S.sup Prod.snd
  let M := p.val+B+3
  let F := M.factorial
  have large : M ≤ F := Nat.self_le_factorial M
  have desert (j : ℕ) (hj : 2 ≤ j) (hB : j ≤ M) : ¬ (F+j).Prime := by
    have div : j ∣ F+j := dvd_add (Nat.dvd_factorial (by omega) hB) dvd_rfl
    intro hp
    rcases (Nat.dvd_prime hp).mp div with h | h <;> omega
  have bound {x y : {p : ℕ // p.Prime}} (hx : x.val ≤ F+1)
      (edge : (affineGraph S).Adj x y) : y.val ≤ F+1 := by
    rcases edge.2 with ⟨ab,mem,eq⟩ | ⟨ab,mem,eq⟩
    · rw [ones ab mem,one_mul] at eq
      have hb : ab.2 ≤ B := Finset.le_sup (f := Prod.snd) mem
      by_contra! above
      have hj : 2 ≤ y.val-F := by omega
      have hM : y.val-F ≤ M := by dsimp [M]; omega
      exact desert _ hj hM (by rw [Nat.add_sub_of_le (by omega : F ≤ y.val)]; exact y.property)
    · rw [ones ab mem,one_mul] at eq
      omega
  refine ((Set.finite_Iic (F+1)).preimage (f := fun q : {p : ℕ // p.Prime} => q.val)
    Subtype.val_injective.injOn).subset ?_
  intro q hq
  change q.val ≤ F+1
  have path := ((affineGraph S).reachable_iff_reflTransGen p q).mp hq
  clear hq
  induction path with
  | refl => dsimp [M] at large; omega
  | tail _ edge ih => exact bound ih edge

theorem main : H1 → H2 → type_of% @OMA.S_mo_300118.main := by
  intro expanding blocks S h p
  let T := S.filter (fun ab => ab.1.Coprime ab.2)
  have good (ab) (mem : ab ∈ T) : 0 < ab.1 ∧ 0 < ab.2 ∧ ab.1.Coprime ab.2 := by
    obtain ⟨hs,hc⟩ := Finset.mem_filter.mp mem
    exact ⟨(h ab hs).1,(h ab hs).2,hc⟩
  let A := T.filter (fun ab => ab.1=1)
  let E := T.filter (fun ab => 1<ab.1)
  let grow (U : Set {p : ℕ // p.Prime}) := ⋃ v ∈ U,
    {w | (affineGraph A).Reachable v w} ∪ {w | (affineGraph E).Reachable v w}
  have fin (U : Set {p : ℕ // p.Prime}) (hU : U.Finite) : (grow U).Finite := by
    apply hU.biUnion
    intro v _
    apply Set.Finite.union
    · exact translation_finite A (fun _ h => (Finset.mem_filter.mp h).2) v
    · apply expanding E _ v
      intro ab mem
      obtain ⟨ht,he⟩ := Finset.mem_filter.mp mem
      exact ⟨he,(good ab ht).2⟩
  obtain ⟨k,hk⟩ := blocks T good p
  have layers (j : ℕ) : (grow^[j] {p}).Finite := by
    induction j with
    | zero => exact Set.finite_singleton p
    | succ j ih => simpa only [Function.iterate_succ_apply'] using fin _ ih
  rw [remove_non_coprime S h]
  exact (layers k).subset hk

end OMA.R_mo_300118_R1
