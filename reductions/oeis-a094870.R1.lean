import OMAStatements.S_oeis_a094870

namespace OMA.R_oeis_a094870_R1

open OMA.S_oeis_a094870 Finset

/-- The number of distinct, still unused forbidden values at the next step is sublinear. -/
def H1 : Prop := ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
  let l := terms n
  let f := (Icc 1 (n/2)).image (fun i => 2*l.getD (n-i) 0 - l.getD (n-2*i) 0)
  ((f \ l.toFinset).card : ℝ) ≤ ε*(n+1)

/-- Uniformly for still unused positive values, the number of past stages
whose progression constraints blocked that value is sublinear. -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℕ, 0<t → t ∉ terms n →
  let f (j : ℕ) := (Icc 1 (j/2)).image
    (fun i => 2*(terms j).getD (j-i) 0 - (terms j).getD (j-2*i) 0)
  (((range n).filter (fun j => t ∈ f j)).card : ℝ) ≤ ε*(n+1)

lemma append_term (n : ℕ) : terms (n+1) = terms n ++ [a (n+1)] := by
  cases n with
  | zero => rfl
  | succ n => simp [a,terms]

variable (F : ℕ → Finset ℕ)
variable (hF : ∀ j, F j = (Icc 1 (j/2)).image
  (fun i => 2*(terms j).getD (j-i) 0 - (terms j).getD (j-2*i) 0))

include hF in
lemma greedy (j : ℕ) : 0 < a (j+1) ∧ a (j+1) ∉ terms j ∧
    ∀ t : ℕ, 0<t → t ∉ terms j → t ∉ F j → a (j+1) ≤ t := by
  cases j with
  | zero => exact ⟨by decide,by simp [terms],fun _ h _ _ => h⟩
  | succ n =>
    let l := terms (n+1)
    let S := {t : ℕ | 0<t ∧ t ∉ l ∧ ∀ i : ℕ, 1 ≤ i → 2*i < n+2 →
      (t : ℤ) - (l.getD (n+1-i) 0 : ℤ) ≠
        (l.getD (n+1-i) 0 : ℤ) - (l.getD (n+1-2*i) 0 : ℤ)}
    have char (t : ℕ) : t ∈ S ↔ 0<t ∧ t ∉ l ∧ t ∉ F (n+1) := by
      rw [hF]
      change (0<t ∧ t ∉ l ∧ _) ↔ 0<t ∧ t ∉ l ∧ t ∉ (Icc 1 ((n+1)/2)).image
        (fun i => 2*l.getD (n+1-i) 0 - l.getD (n+1-2*i) 0)
      simp only [mem_image,mem_Icc]
      constructor
      · rintro ⟨ht,hl,ha⟩
        refine ⟨ht,hl,?_⟩
        rintro ⟨i,⟨h₁,h₂⟩,he⟩
        exact ha i h₁ (by omega) (by omega)
      · rintro ⟨ht,hl,hb⟩
        refine ⟨ht,hl,?_⟩
        intro i h₁ h₂ he
        exact hb ⟨i,⟨h₁,by omega⟩,by omega⟩
    let V := F (n+1) ∪ l.toFinset
    have ne : S.Nonempty := by
      obtain ⟨t,ht,hv⟩ := exists_mem_notMem_of_card_lt_card (s:=V) (t:=Icc 1 (V.card+1))
        (by simp)
      simp only [V,mem_union,List.mem_toFinset,not_or] at hv
      exact ⟨t,(char t).2 ⟨(mem_Icc.mp ht).1,hv.2,hv.1⟩⟩
    have eq : a (n+2) = sInf S := by simp [a,terms,S,l]
    rw [eq]
    have hm := (char _).1 (Nat.sInf_mem ne)
    exact ⟨hm.1,hm.2.1,fun t ht hl hf => Nat.sInf_le ((char t).2 ⟨ht,hl,hf⟩)⟩

lemma terms_subset {i j : ℕ} (h : i ≤ j) : terms i ⊆ terms j := by
  induction h with
  | refl => intro t ht; exact ht
  | step h ih =>
    intro t ht
    rw [append_term]
    exact List.mem_append_left _ (ih ht)

lemma past {i n : ℕ} (hi : i<n) : a (i+1) ∈ terms n :=
  terms_subset (show i+1≤n by omega) (by rw [append_term]; simp)

include hF in
lemma distinct : Function.Injective (fun j : ℕ => a (j+1)) := by
  intro i j he
  have never {u v : ℕ} (h : u<v) : a (u+1) ≠ a (v+1) := by
    intro eq
    exact (greedy F hF v).2.1 (eq ▸ past h)
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (never h he)
  · exact h
  · exact False.elim (never h he.symm)

include hF in
lemma displacement (n : ℕ) :
    a (n+1) ≤ n+1+(F n \ (terms n).toFinset).card ∧
    n+1 ≤ a (n+1)+((range n).filter fun j => a (n+1) ∈ F j).card := by
  let t := a (n+1)
  let V := F n ∪ (terms n).toFinset
  have gt := greedy F hF n
  have len (j : ℕ) : (terms j).length = j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [append_term]; simp [ih]
  constructor
  · obtain ⟨z,hz,hv⟩ := exists_mem_notMem_of_card_lt_card (s:=V) (t:=Icc 1 (V.card+1))
      (by simp)
    simp only [V,mem_union,List.mem_toFinset,not_or] at hv
    obtain ⟨pos,up⟩ := mem_Icc.mp hz
    have choice := gt.2.2 z pos hv.2 hv.1
    have size := card_sdiff_add_card (F n) (terms n).toFinset
    have used := (List.toFinset_card_le (terms n)).trans_eq (len n)
    dsimp [V] at up
    omega
  · let U := (range n).filter (fun j => t ∉ F j)
    have incl : U.image (fun j => a (j+1)) ⊆ Ico 1 t := by
      intro z hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      obtain ⟨hj,hf⟩ := mem_filter.mp hj
      have jn := mem_range.mp hj
      have gj := greedy F hF j
      have fresh : t ∉ terms j := fun ht => gt.2.1 (terms_subset jn.le ht)
      have le := gj.2.2 t gt.1 fresh hf
      have ne : a (j+1) ≠ t := fun he => gt.2.1 (show t ∈ terms n from he ▸ past jn)
      exact mem_Ico.mpr ⟨gj.1,lt_of_le_of_ne le ne⟩
    have small := card_le_card incl
    rw [card_image_of_injective _ (distinct F hF),Nat.card_Ico] at small
    have total := card_filter_add_card_filter_not (s:=range n) (fun j => t ∈ F j)
    rw [card_range] at total
    change _ + U.card = n at total
    change n+1 ≤ t+((range n).filter fun j => t ∈ F j).card
    have ht : 0<t := gt.1
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a094870.main := by
  intro h₁ h₂
  let F (j : ℕ) := (Icc 1 (j/2)).image
    (fun i => 2*(terms j).getD (j-i) 0 - (terms j).getD (j-2*i) 0)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := h₁ (ε/2) (by positivity)
  obtain ⟨M,hM⟩ := h₂ (ε/2) (by positivity)
  refine ⟨max N M + 1,?_⟩
  intro k hk
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  have ⟨up,lo⟩ := displacement F (fun _ => rfl) n
  have g := greedy F (fun _ => rfl) n
  have u := hN n (by omega)
  have v := hM n (by omega) _ g.1 g.2.1
  change ((F n \ (terms n).toFinset).card : ℝ) ≤ _ at u
  change (((range n).filter (fun j => a (n+1) ∈ F j)).card : ℝ) ≤ _ at v
  have ur : (a (n+1) : ℝ) ≤ n+1+((F n \ (terms n).toFinset).card : ℝ) := by exact_mod_cast up
  have lr : (n : ℝ)+1 ≤ a (n+1)+(((range n).filter (fun j => a (n+1) ∈ F j)).card : ℝ) := by exact_mod_cast lo
  rw [Real.dist_eq,abs_lt,Nat.cast_succ]
  have pos : (0 : ℝ) < n+1 := by positivity
  constructor
  · apply sub_lt_iff_lt_add.mp
    apply (lt_div_iff₀ pos).mpr
    nlinarith [mul_pos hε pos]
  · apply sub_lt_iff_lt_add.mpr
    apply (div_lt_iff₀ pos).mpr
    nlinarith [mul_pos hε pos]

end OMA.R_oeis_a094870_R1
