import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2

-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H1.R5 of step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H1
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R5

/-! Each quotient digit deletes one of three labels on its own support. Untagged
points survive all three choices, so the surviving mass depends on the number of
supports containing each point. A progression is eliminated when its step divided
by the digit scale is a unit modulo three and all its vertices are tagged.
The first step is a numerical estimate for these partial digit covers with an
explicit residual cost. The second step is finite weighted sampling and deletion.
The indicator chart follows the merged reflection reduction and notes #198895 and #199419. -/

open Finset

def H1 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N → N*(A ∩ Icc (t+1) (t+M)).card^3 < M*A.card^3) →
    N < ((A ×ˢ Icc 1 N).filter (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A)).card →
    ((A ×ˢ A).image (fun p => p.1+p.2)).card^2 ≤ N*A.card →
    ∃ (qs : List (ℕ × Finset ℕ)) (m b : ℕ), 0 < m ∧ 0 < b ∧ A.card^3 ≤ K*N*b^2 ∧
      let w (x : ℕ) : ℕ := (qs.map (fun q => if x ∈ q.2 then 2 else 3)).prod
      let E := (A ×ˢ Icc 1 N).filter (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A ∧
        ¬ ∃ q ∈ qs, 0 < q.1 ∧ q.1 ∣ p.2 ∧ (p.2/q.1)%3 ≠ 0 ∧
          p.1 ∈ q.2 ∧ p.1+p.2 ∈ q.2 ∧ p.1+2*p.2 ∈ q.2)
      m^3 * (3^qs.length*b) + ∑ p ∈ E, min (w p.1) (min (w (p.1+p.2)) (w (p.1+2*p.2))) ≤
        m^2 * ∑ x ∈ A, w x

/-- Weighted alteration on the unresolved triples. Sample points with probability 1/m,
then delete a cheapest vertex of each sampled edge. Each edge has three distinct vertices. -/
def H2 : Prop :=
  ∀ (A : Finset ℕ) (E : Finset (ℕ × ℕ)) (w : ℕ → ℕ) (m : ℕ), 0 < m →
    (∀ p ∈ E, 0 < p.2 ∧ p.1 ∈ A ∧ p.1+p.2 ∈ A ∧ p.1+2*p.2 ∈ A) →
    ∃ C ⊆ A, (∀ p ∈ E, p.1 ∈ C → p.1+p.2 ∈ C → p.1+2*p.2 ∉ C) ∧
      m^2 * (∑ x ∈ A, w x) ≤ m^3 * (∑ x ∈ C, w x) +
        ∑ p ∈ E, min (w p.1) (min (w (p.1+p.2)) (w (p.1+2*p.2)))

theorem indicator_chart {A B : Finset ℕ} {N K : ℕ}
    (hB : B ⊆ A) (hA : A ⊆ Icc 1 N) (hn : B.Nonempty)
    (E : Finset (ℕ × ℕ))
    (hE : ∀ a t : ℕ, 0 < t → a ∈ B → a+t ∈ B → a+2*t ∈ B → (a,t) ∈ E)
    (hK : A.card^3 * (B.card+E.card) ≤ K*N*B.card^3) :
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (d : ℕ) (φ : ℕ → Fin d → ℤ) (E : Finset (ℕ×ℕ)),
      Set.InjOn φ (B : Set ℕ) ∧
      (∀ a t : ℕ, 0<t → a∈B → a+t∈B → a+2*t∈B →
        (¬∀ i, φ a i + φ (a+2*t) i = 2*φ (a+t) i) → (a,t)∈E) ∧
      A.card^3 * ((B.image (fun x => ∑ i, (φ x i)^2)).card)^2 * (B.card+E.card)
        ≤ K*N*B.card^3 := by
  classical
  let φ (x : ℕ) (i : Fin (N+1)) : ℤ := if i.val = x then 1 else 0
  have ix {x : ℕ} (hx : x ∈ B) : x < N+1 := by
    have := (mem_Icc.mp (hA (hB hx))).2
    omega
  refine ⟨B,hB,hn,N+1,φ,E,?_,fun a t ht ha hm he _ => hE a t ht ha hm he,?_⟩
  · intro x hx y hy h
    have eq := congrFun h (⟨x,ix hx⟩ : Fin (N+1))
    by_contra hne
    simp [φ,hne] at eq
  · have him : B.image (fun x => ∑ i, (φ x i)^2) = {1} := by
      have hval (x : ℕ) (hx : x ∈ B) : (∑ i, (φ x i)^2) = 1 := by
        let j : Fin (N+1) := ⟨x,ix hx⟩
        rw [Finset.sum_eq_single j]
        · simp [φ,j]
        · intro b _ hb
          have hh : b.val ≠ x := fun h => hb (Fin.ext h)
          simp [φ,hh]
        · simp
      ext z
      simp only [mem_image,mem_singleton]
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact hval x hx
      · rintro rfl
        obtain ⟨x,hx⟩ := hn
        exact ⟨x,hx,hval x hx⟩
    rw [him]
    simpa using hK


private theorem oneRound (A : Finset ℕ) (f : ℕ → Option (Fin 3)) (w : ℕ → ℕ) :
    ∃ i : Fin 3, ∑ x ∈ A, (if (f x).isSome then 2 else 3) * w x ≤
      3 * ∑ x ∈ A.filter (fun x => f x ≠ some i), w x := by
  classical
  let mass (i : Fin 3) := ∑ x ∈ A.filter (fun x => f x ≠ some i), w x
  have hsum : ∑ i : Fin 3, mass i = ∑ x ∈ A, (if (f x).isSome then 2 else 3) * w x := by
    simp only [mass, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    split_ifs with h
    · obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp h
      fin_cases i <;> simp [hi, Fin.sum_univ_three] <;> omega
    · have hn : f x = none := by simpa using h
      simp [hn]

  rw [← hsum]
  change ∃ i, ∑ j : Fin 3, mass j ≤ 3 * mass i
  rw [Fin.sum_univ_three]
  by_contra! h
  have := h 0
  have := h 1
  have := h 2
  omega


private theorem extract (fs : List (ℕ → Option (Fin 3))) (A : Finset ℕ) :
    ∃ B ⊆ A, (∑ x ∈ A, (fs.map (fun f => if (f x).isSome then 2 else 3)).prod) ≤ 3^fs.length * B.card ∧
      ∀ a d : ℕ, a ∈ B → a+d ∈ B → a+2*d ∈ B → ∀ f ∈ fs, ¬ (∀ i : Fin 3, f a = some i ∨ f (a+d) = some i ∨ f (a+2*d) = some i) := by
  classical
  induction fs generalizing A with
  | nil => exact ⟨A,Subset.rfl,by simp,by simp⟩
  | cons f fs ih =>
    obtain ⟨i, hi⟩ := oneRound A f (fun x => (fs.map (fun f => if (f x).isSome then 2 else 3)).prod)
    obtain ⟨B,hB,hsize,htr⟩ := ih (A.filter (fun x => f x ≠ some i))
    refine ⟨B,hB.trans (filter_subset _ _),?_,?_⟩
    · change (∑ x ∈ A, (if (f x).isSome then 2 else 3) * (fs.map (fun f => if (f x).isSome then 2 else 3)).prod) ≤ _
      exact hi.trans (by simpa [pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using Nat.mul_le_mul_left 3 hsize)
    · intro a d ha hb hc g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · intro hcov
        have h0 := (mem_filter.mp (hB ha)).2
        have h1 := (mem_filter.mp (hB hb)).2
        have h2 := (mem_filter.mp (hB hc)).2
        rcases hcov i with h | h | h
        · exact h0 h
        · exact h1 h
        · exact h2 h
      · exact htr a d ha hb hc g hg


private theorem quotient_digit (a q k : ℕ) (hq : 0 < q) (hk : k % 3 ≠ 0) :
    ∀ i : Fin 3, a/q % 3 = i.val ∨ (a+q*k)/q % 3 = i.val ∨ (a+2*(q*k))/q % 3 = i.val := by
  intro i
  have h1 : (a+q*k)/q = a/q+k := by rw [Nat.add_mul_div_left _ _ hq]
  have h2 : (a+2*(q*k))/q = a/q+2*k := by
    rw [show 2*(q*k)=q*(2*k) by ring, Nat.add_mul_div_left _ _ hq]
  rw [h1,h2]
  generalize a / q = b
  have hb : b % 3 < 3 := Nat.mod_lt _ (by decide)
  have hk' : k % 3 < 3 := Nat.mod_lt _ (by decide)
  rw [Nat.add_mod b k, Nat.add_mod b (2*k), Nat.mul_mod 2 k]
  fin_cases i <;> interval_cases b % 3 <;> interval_cases k % 3 <;> simp_all


theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2.H1 := by
  classical
  rintro ⟨K, hK⟩ halt
  refine ⟨K, ?_⟩
  intro N A hN hA h4 hflat hcount hsum
  obtain ⟨qs,m,b,hm,hb,hcost,hbudget⟩ := hK N A hN hA h4 hflat hcount hsum
  let w (x : ℕ) : ℕ := (qs.map (fun q => if x ∈ q.2 then 2 else 3)).prod
  let E := (A ×ˢ Icc 1 N).filter (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A ∧
        ¬ ∃ q ∈ qs, 0 < q.1 ∧ q.1 ∣ p.2 ∧ (p.2/q.1)%3 ≠ 0 ∧
          p.1 ∈ q.2 ∧ p.1+p.2 ∈ q.2 ∧ p.1+2*p.2 ∈ q.2)
  obtain ⟨C,hCA,hclean,hgain⟩ := halt A E w m hm (by
    intro p hp
    obtain ⟨hpair,hmiddle,hend,_⟩ := mem_filter.mp hp
    obtain ⟨ha,hd⟩ := mem_product.mp hpair
    exact ⟨(mem_Icc.mp hd).1,ha,hmiddle,hend⟩)
  let rule (q : ℕ × Finset ℕ) (x : ℕ) : Option (Fin 3) :=
    if x ∈ q.2 then some ⟨x/q.1%3, Nat.mod_lt _ (by decide)⟩ else none
  obtain ⟨B,hBC,hsize,hno⟩ := extract (qs.map rule) C
  have hw (x : ℕ) : ((qs.map rule).map (fun f => if (f x).isSome then 2 else 3)).prod = w x := by
    simp only [List.map_map,w]
    congr 1
    apply List.map_congr_left
    intro q _
    by_cases hx : x ∈ q.2 <;> simp [rule,hx]
  simp only [hw,List.length_map] at hsize
  have hbC : 3^qs.length*b ≤ ∑ x ∈ C, w x := by
    have h := le_trans hbudget hgain
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hm 3)
    exact Nat.le_of_add_le_add_right h
  have hbB : b ≤ B.card := Nat.le_of_mul_le_mul_left (hbC.trans hsize) (by positivity)
  have hBA := hBC.trans hCA
  apply indicator_chart hBA hA (card_pos.mp (hb.trans_le hbB)) ∅
  · intro a d hd ha hh he
    have haA := hBA ha
    have hhA := hBA hh
    have heA := hBA he
    have hdN := (mem_Icc.mp (hA heA)).2
    by_contra _
    have hresolved : ∃ q ∈ qs, 0 < q.1 ∧ q.1 ∣ d ∧ (d/q.1)%3 ≠ 0 ∧
          a ∈ q.2 ∧ a+d ∈ q.2 ∧ a+2*d ∈ q.2 := by
      by_contra hnone
      have hE : (a,d) ∈ E := mem_filter.mpr
        ⟨mem_product.mpr ⟨haA,mem_Icc.mpr ⟨hd,by omega⟩⟩,hhA,heA,hnone⟩
      exact hclean _ hE (hBC ha) (hBC hh) (hBC he)
    obtain ⟨q,hq,hpos,⟨k,rfl⟩,hmod,h0,h1,h2⟩ := hresolved
    have hk : k % 3 ≠ 0 := by simpa [Nat.mul_div_cancel_left _ hpos] using hmod
    apply hno a _ ha hh he _ (List.mem_map.mpr ⟨q,hq,rfl⟩)
    intro i
    simpa [rule,h0,h1,h2,Fin.ext_iff] using quotient_digit a q.1 k hpos hk i
  · simp only [card_empty, Nat.add_zero]
    calc
      A.card^3 * B.card ≤ (K*N*b^2) * B.card := Nat.mul_le_mul_right _ hcost
      _ ≤ (K*N*B.card^2) * B.card := by gcongr
      _ = K*N*B.card^3 := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R5
