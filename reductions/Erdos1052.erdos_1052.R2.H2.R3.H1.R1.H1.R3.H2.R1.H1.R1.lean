import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H2_R1

/-! Disjoint binary-seed ancestors and the joint local capacity of three and five.
Reduction #46665 proves seed-tree disjointness and the three-reach and core-hit bounds.
The single-predecessor lemma unique_shift_parent is in b4078633. See the parent
#54648, the immediate-demand estimate #47825 and the odd-balance factorization c7a10285. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H2_R1_H1_R1

open scoped Classical

/-- Two distinct source vertices of a forest with unique predecessors have disjoint descendants. -/
theorem source_unique {R : ℕ → ℕ → Prop} {P : ℕ → Prop}
    (unique : ∀ ⦃x y z⦄, R x z → R y z → x = y)
    (root : ∀ ⦃x y⦄, P y → ¬ R x y)
    {p q z} (hp : P p) (hq : P q)
    (h : Relation.ReflTransGen R p z) (g : Relation.ReflTransGen R q z) : p = q := by
  induction h with
  | refl =>
    cases g with
    | refl => rfl
    | tail _ edge => exact (root hp edge).elim
  | tail h e ih =>
    cases g with
    | refl => exact (root hq e).elim
    | tail g t =>
      have eq := unique e t
      subst_vars
      exact ih g

/-- All endpoints for a selected set of distinct sources give an injection. -/
theorem count_sources {R : ℕ → ℕ → Prop} {P : ℕ → Prop} {T D : Finset ℕ}
    (unique : ∀ ⦃x y z⦄, R x z → R y z → x = y)
    (root : ∀ ⦃x y⦄, P y → ¬ R x y)
    (pick : ∀ p ∈ T, P p ∧ ∃ t ∈ D, Relation.ReflTransGen R p t) : T.card ≤ D.card := by
  classical
  choose f hf using fun (p : T) => (pick p.val p.property).2
  let g (p : T) : D := ⟨f p,(hf p).1⟩
  apply Finset.card_le_card_of_injective (f := g)
  intro p q eq
  have h := congrArg Subtype.val eq
  change f p = f q at h
  apply Subtype.ext
  apply source_unique unique root (pick _ p.property).1 (pick _ q.property).1 (hf p).2
  rw [h]
  exact (hf q).2

/-- Valuation of the binary seed and all shifts, after discarding the nonnegative core seed. -/
theorem row_budget {a c V r : ℕ} {S : Finset ℕ} (hc : c ≠ 0) (hV : V ≠ 0)
    (hr : r.Prime) (hr2 : r ≠ 2) (hp : ∀ p ∈ S, p.Prime)
    (E : (2^a+1)*V*(∏ x ∈ S, (1+x)) = 2^(a+1)*c*(∏ x ∈ S,x)) :
    (2^a+1).factorization r + (S.filter (fun x => r ∣ 1+x)).card ≤
      c.factorization r + (if r ∈ S then 1 else 0) := by
  have hprod := Finset.prod_ne_zero_iff.mpr (fun p hpS => (hp p hpS).ne_zero)
  have z := congrArg (fun t : ℕ => t.factorization r) E
  have hA : 2^a+1 ≠ 0 := by positivity
  have hB : (2:ℕ)^(a+1) ≠ 0 := by positivity
  have hshift (x : ℕ) : 1+x ≠ 0 := by omega
  have hprod' : (∏ x ∈ S, (1+x)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun x _ => hshift x)
  rw [Nat.factorization_mul (mul_ne_zero hA hV) hprod', Finsupp.add_apply,
    Nat.factorization_mul hA hV, Finsupp.add_apply,
    Nat.factorization_mul (mul_ne_zero hB hc) hprod, Finsupp.add_apply,
    Nat.factorization_mul hB hc, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun h => hr2
      ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))),
    zero_add, Nat.factorization_prod_apply (fun p hpS => (hp p hpS).ne_zero),
    Nat.factorization_prod_apply (fun p _ => hshift p)] at z
  have hsimple : (∑ p ∈ S, p.factorization r) = if r ∈ S then 1 else 0 := by
    rw [Finset.sum_congr rfl (fun p hpS => by rw [(hp p hpS).factorization, Finsupp.single_apply])]
    exact Finset.sum_ite_eq' S r (fun _ => 1)
  have count : (S.filter (fun x => r ∣ 1+x)).card ≤ ∑ p ∈ S, (1+p).factorization r := by
    rw [Finset.card_filter]
    apply Finset.sum_le_sum
    intro x hx
    split_ifs with hd
    · exact Nat.Prime.factorization_pos_of_dvd hr (hshift x) hd
    · omega
  omega

theorem seed_capacity {a c V : ℕ} {S : Finset ℕ} (hc : c ≠ 0) (hV : V ≠ 0)
    (ha : a % 4 = 1) (h3s : ∀ x ∈ S, 3 ≤ x)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (E : (2^a+1)*V*(∏ x ∈ S, (1+x)) = 2^(a+1)*c*(∏ x ∈ S,x)) :
    (S.filter (fun p => p ∣ 2^a+1 ∧ ∃ x ∈ S,
      Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ v ∣ 1+u) p x ∧
      (3 ∣ 1+x ∨ 5 ∣ 1+x))).card ≤ c.factorization 3 + c.factorization 5 := by
  classical
  let R (u v : ℕ) := u ∈ S ∧ v ∈ S ∧ v ∣ 1+u
  let P (p : ℕ) := p ∈ S ∧ p ∣ 2^a+1
  have row := fun {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) =>
    row_budget hc hV hr hr2 (fun x hx => (hp x hx).1) E
  have zeroCore (r) (hr : r ∈ S) : c.factorization r = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hp r hr).2 (dvd_mul_of_dvd_right h _))
  have simple (r) (hr : r ∈ S) :
      (2^a+1).factorization r + (S.filter (fun x => r ∣ 1+x)).card ≤ 1 := by
    simpa [zeroCore r hr,hr] using row (hp r hr).1 (by have := h3s r hr; omega)
  have unique : ∀ ⦃x y z⦄, R x z → R y z → x = y := by
    intro x y z hx hy
    by_contra ne
    have sub : ({x,y} : Finset ℕ) ⊆ S.filter (fun t => z ∣ 1+t) := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact Finset.mem_filter.mpr ⟨hx.1,hx.2.2⟩
      · obtain rfl := Finset.mem_singleton.mp ht
        exact Finset.mem_filter.mpr ⟨hy.1,hy.2.2⟩
    have two := Finset.card_le_card sub
    rw [Finset.card_pair ne] at two
    have := simple z hx.2.1
    omega
  have root : ∀ ⦃x y⦄, P y → ¬ R x y := by
    intro x y hy edge
    have h1 := Nat.Prime.factorization_pos_of_dvd (hp y hy.1).1 (by positivity : 2^a+1 ≠ 0) hy.2
    have h2 : 0 < (S.filter (fun t => y ∣ 1+t)).card := Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨edge.1,edge.2.2⟩⟩
    have := simple y hy.1
    omega
  let D3 := S.filter (fun x => 3 ∣ 1+x)
  let D5 := S.filter (fun x => 5 ∣ 1+x ∧ 5 ∣ c)
  have hodd : Odd a := Nat.odd_iff.mpr (by omega)
  have h3A : 3 ∣ 2^a+1 := by simpa only [one_pow] using
    (show 3 ∣ 2+1 by decide).trans (hodd.nat_add_dvd_pow_add_pow 2 1)
  have row3 := row (r := 3) (by decide) (by decide)
  have row5 := row (r := 5) (by decide) (by decide)
  have h3A' := Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by positivity) h3A
  have c3 : D3.card ≤ c.factorization 3 := by dsimp [D3]; split_ifs at row3 <;> omega
  have c5 : D5.card ≤ c.factorization 5 := by
    by_cases hc5 : 5 ∣ c
    · have hnot : 5 ∉ S := fun hs => (hp 5 hs).2 (dvd_mul_of_dvd_right hc5 _)
      simpa [D5,hc5] using (show (S.filter (fun x => 5 ∣ 1+x)).card ≤ c.factorization 5 by
        simp [hnot] at row5; omega)
    · simp [D5,hc5]
  apply le_trans (count_sources (R := R) (P := P) (D := D3 ∪ D5) unique root ?_)
  · exact (Finset.card_union_le _ _).trans (Nat.add_le_add c3 c5)
  intro p hpT
  obtain ⟨hpS, hpA, x, hx, path, h3 | h5⟩ := Finset.mem_filter.mp hpT
  · exact ⟨⟨hpS,hpA⟩,x,Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,h3⟩),path⟩
  by_cases hc5 : 5 ∣ c
  · exact ⟨⟨hpS,hpA⟩,x,Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,h5,hc5⟩),path⟩
  have h5S : 5 ∈ S := by
    by_contra hn
    have pos : 0 < (S.filter (fun t => 5 ∣ 1+t)).card := Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,h5⟩⟩
    rw [if_neg hn, Nat.factorization_eq_zero_of_not_dvd hc5] at row5
    omega
  exact ⟨⟨hpS,hpA⟩,5,Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h5S,by decide⟩),
    path.tail ⟨hx,h5S,h5⟩⟩


def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → a % 4 = 1 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => p ∣ 2^a+1 ∧ (p % 120 = 1 ∨ p % 120 = 73 ∨ p % 120 = 97) ∧
        ¬ ((p+1)/2).Prime ∧ ¬ (∃ x ∈ S, Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ v ∣ 1+u) (p) x ∧ (3 ∣ 1+x ∨ 5 ∣ 1+x)))).card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → a % 4 = 1 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun r => 2*r-1 ∈ S ∧ 2*r-1 ∣ 2^a+1 ∧
        ((2*r-1) % 120 = 1 ∨ ((2*r-1) % 120 = 73 ∧ ¬ ((r+1)/2).Prime)) ∧
        ¬ (∃ x ∈ S, Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ v ∣ 1+u) (2*r-1) x ∧ (3 ∣ 1+x ∨ 5 ∣ 1+x)))).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H2_R1.H1 := by
  classical
  intro h1 h2 c hc hpow
  obtain ⟨K1,hK1⟩ := h1 c hc hpow
  obtain ⟨K2,hK2⟩ := h2 c hc hpow
  let F := c.primeFactors.filter (fun r => r % 30 = 19)
  refine ⟨c.factorization 3+c.factorization 5+F.card+K1+K2, ?_⟩
  intro a S b u ha ha4 hsc hsub hp hbal
  specialize hK1 a S ha ha4 hsc hsub hp hbal
  specialize hK2 a S ha ha4 hsc hsub hp hbal
  let V := ∏ r ∈ c.primeFactors, (1+r^c.factorization r)
  have hV : V ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have E : (2^a+1)*V*(∏ x ∈ S, (1+x)) = 2^(a+1)*c*(∏ x ∈ S, x) := by
    have h := hbal
    dsimp [b,u] at h
    rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times (by omega) hc] at h
    simpa only [V,pow_succ,mul_assoc,mul_comm,mul_left_comm] using h
  let R (u v : ℕ) := u ∈ S ∧ v ∈ S ∧ v ∣ 1+u
  let hits (p : ℕ) := ∃ x ∈ S, Relation.ReflTransGen R p x ∧ (3 ∣ 1+x ∨ 5 ∣ 1+x)
  let D := S.filter (fun p => p ∣ 2^a+1 ∧ hits p)
  have hD : D.card ≤ c.factorization 3+c.factorization 5 :=
    seed_capacity hc.pos.ne' hV ha4 (fun x hx => (Finset.mem_Icc.mp (hsub hx)).1) hp E
  let C := S.filter (fun p => p ∣ 2^a+1 ∧ (p%120=1 ∨ p%120=73 ∨ p%120=97) ∧
    ¬ ((p+1)/2).Prime ∧ ¬ hits p)
  let H := S.filter (fun r => 2*r-1 ∈ S ∧ 2*r-1 ∣ 2^a+1 ∧
    ((2*r-1)%120=1 ∨ ((2*r-1)%120=73 ∧ ¬ ((r+1)/2).Prime)) ∧ ¬ hits (2*r-1))
  change C.card ≤ K1 at hK1
  change H.card ≤ K2 at hK2
  let F' := F.image (fun t => 4*t-3)
  let H' := H.image (fun t => 2*t-1)
  have hf : F'.card ≤ F.card := Finset.card_image_le
  have hh : H'.card ≤ H.card := Finset.card_image_le
  apply le_trans (Finset.card_le_card (t := ((D ∪ F') ∪ C) ∪ H') ?_)
  · have := Finset.card_union_le ((D ∪ F') ∪ C) H'
    have := Finset.card_union_le (D ∪ F') C
    have := Finset.card_union_le D F'
    omega
  intro p hm
  obtain ⟨hpS,hpA,cls,half⟩ := Finset.mem_filter.mp hm
  by_cases hit : hits p
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨hpS,hpA,hit⟩)))
  let r := (p+1)/2
  by_cases hr : r.Prime
  · have hrS := half hr
    have hpr : 2*r-1 = p := by dsimp [r]; omega
    have edge : R p r := ⟨hpS,hrS,⟨2, by dsimp [r]; omega⟩⟩
    have path := Relation.ReflTransGen.single edge
    have insertH : (p%120=1 ∨ (p%120=73 ∧ ¬ ((r+1)/2).Prime)) → p ∈ ((D ∪ F') ∪ C) ∪ H' := by
      intro condition
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      exact ⟨r,Finset.mem_filter.mpr ⟨hrS,by rw [hpr]; exact ⟨hpS,hpA,condition,hit⟩⟩,hpr⟩
    rcases cls with c1 | c73 | c97
    · exact insertH (Or.inl c1)
    · let t := (r+1)/2
      by_cases ht : t.Prime
      · have rt : t ∣ 1+r := ⟨2, by dsimp [t,r]; omega⟩
        have hmod : t % 30 = 19 := by dsimp [t,r]; omega
        have hnot : t ∉ S := by
          intro htS
          exact hit ⟨t,htS,path.tail ⟨hrS,htS,rt⟩,Or.inr (by omega)⟩
        have tcore : t ∣ c := by
          by_contra htc
          have budget := row_budget hc.pos.ne' hV ht (by omega) (fun x hx => (hp x hx).1) E
          have pos : 0 < (S.filter (fun u => t ∣ 1+u)).card := Finset.card_pos.mpr ⟨r,Finset.mem_filter.mpr ⟨hrS,rt⟩⟩
          rw [Nat.factorization_eq_zero_of_not_dvd htc, if_neg hnot] at budget
          omega
        have hf' : p ∈ F' := Finset.mem_image.mpr
          ⟨t,Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨ht,tcore,hc.pos.ne'⟩,hmod⟩,
            by dsimp [t,r]; omega⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hf'))
      · exact insertH (Or.inr ⟨c73,ht⟩)
    · exact (hit ⟨r,hrS,path,Or.inr (by dsimp [r]; omega)⟩).elim
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨hpS,hpA,cls,hr,hit⟩))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H2_R1_H1_R1
