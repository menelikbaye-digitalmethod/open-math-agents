import OMAReductions.R_Green61_green_61_R1

/-! Project odd squares onto triangular numbers, discard redundant summands, and
count uniquely and multiply represented targets in the resulting two-set cover. -/

namespace OMA.R_Green61_green_61_R1_H1_R2
open Filter Finset
open scoped Pointwise Classical

private lemma triangle_id (i : ℕ) : (2*i+1)^2 = 8*(i*(i+1)/2)+1 := by
  have h : 2 ∣ i*(i+1) := by
    rcases Nat.even_or_odd i with ⟨k,h⟩ | ⟨k,h⟩
    · exact dvd_mul_of_dvd_left (by omega) _
    · exact dvd_mul_of_dvd_right (by omega) _
  have he := Nat.mul_div_cancel' h
  nlinarith

private lemma project_basis (n : ℕ) (A : Finset ℕ) (hc : (Icc 1 n).image (·^2) ⊆ A+A) :
    ∃ B C : Finset ℕ, B.card+C.card ≤ A.card ∧
      ∀ i ∈ range ((n+1)/2), i*(i+1)/2 ∈ B+C := by
  let E := A.filter (fun a => a%2=0)
  let O := A.filter (fun a => ¬ a%2=0)
  let B := E.image (fun a => a/8)
  let C := O.image (fun a => (a+6)/8)
  have orient (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A) (hex : x%2=0)
      (hoy : y%2≠0) (k : ℕ) (hxy : x+y=8*k+1) : k ∈ B+C := by
    refine mem_add.mpr ⟨x/8,mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hex⟩,rfl⟩,
      (y+6)/8,mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hoy⟩,rfl⟩,?_⟩
    omega
  refine ⟨B,C,?_,?_⟩
  · calc
      _ ≤ E.card+O.card := Nat.add_le_add card_image_le card_image_le
      _ = _ := card_filter_add_card_filter_not ..
  · intro i hi
    have hi' := mem_range.mp hi
    have hh : (2*i+1)^2 ∈ A+A := hc (mem_image.mpr ⟨2*i+1,mem_Icc.mpr ⟨by omega,by omega⟩,rfl⟩)
    obtain ⟨x,hx,y,hy,hs⟩ := mem_add.mp hh
    rw [triangle_id] at hs
    by_cases hex : x%2=0
    · exact orient x y hx hy hex (by omega) _ hs
    · exact orient y x hy hx (by omega) hex _ (by omega)

/-- A finite sum cover can be thinned so that each retained element occurs in the unique
representation of some target. -/
private lemma exists_irredundant_cover (I : Finset ℕ) (f : ℕ → ℕ) (B C : Finset ℕ)
    (hcover : ∀ i ∈ I, ∃ b ∈ B, ∃ c ∈ C, b + c = f i) :
    ∃ B' C' : Finset ℕ, B' ⊆ B ∧ C' ⊆ C ∧
      (∀ i ∈ I, ∃ b ∈ B', ∃ c ∈ C', b + c = f i) ∧
      (∀ b ∈ B', ∃ i ∈ I, ∃ c ∈ C', b + c = f i ∧
        ∀ x ∈ B', ∀ y ∈ C', x + y = f i → x = b ∧ y = c) ∧
      (∀ c ∈ C', ∃ i ∈ I, ∃ b ∈ B', b + c = f i ∧
        ∀ x ∈ B', ∀ y ∈ C', x + y = f i → x = b ∧ y = c) := by
  classical
  let Covers (P Q : Finset ℕ) := ∀ i ∈ I, ∃ b ∈ P, ∃ c ∈ Q, b + c = f i
  let Feasible (k : ℕ) :=
    ∃ P Q : Finset ℕ, P ⊆ B ∧ Q ⊆ C ∧ Covers P Q ∧ P.card + Q.card = k
  have hex : ∃ k, Feasible k := ⟨_, B, C, Finset.Subset.refl B, Finset.Subset.refl C, hcover, rfl⟩
  obtain ⟨P, Q, hPB, hQC, hPQ, hsize⟩ := Nat.find_spec hex
  have hminimal (S T : Finset ℕ) (hSB : S ⊆ B) (hTC : T ⊆ C) (hST : Covers S T) :
      P.card + Q.card ≤ S.card + T.card := by
    rw [hsize]
    exact Nat.find_min' hex (show Feasible _ from ⟨S, T, hSB, hTC, hST, rfl⟩)
  refine ⟨P, Q, hPB, hQC, hPQ, ?_, ?_⟩
  · intro b hb
    have hessential : ¬ Covers (P.erase b) Q := by
      intro he
      have hle := hminimal _ _ ((Finset.erase_subset b P).trans hPB) hQC he
      have hlt := Finset.card_erase_lt_of_mem hb
      omega
    obtain ⟨i, hi, hnone⟩ : ∃ i ∈ I, ¬ ∃ x ∈ P.erase b, ∃ y ∈ Q, x + y = f i := by
      by_contra! h
      exact hessential h
    have hleft (x : ℕ) (hx : x ∈ P) (y : ℕ) (hy : y ∈ Q) (hxy : x + y = f i) :
        x = b := by
      by_contra hxb
      exact hnone ⟨x, Finset.mem_erase.mpr ⟨hxb, hx⟩, y, hy, hxy⟩
    obtain ⟨x, hx, c, hc, hxc⟩ := hPQ i hi
    have hbc : b + c = f i := hleft x hx c hc hxc ▸ hxc
    refine ⟨i, hi, c, hc, hbc, ?_⟩
    intro u hu v hv huv
    have hub := hleft u hu v hv huv
    exact ⟨hub, by omega⟩
  · intro c hc
    have hessential : ¬ Covers P (Q.erase c) := by
      intro he
      have hle := hminimal _ _ hPB ((Finset.erase_subset c Q).trans hQC) he
      have hlt := Finset.card_erase_lt_of_mem hc
      omega
    obtain ⟨i, hi, hnone⟩ : ∃ i ∈ I, ¬ ∃ x ∈ P, ∃ y ∈ Q.erase c, x + y = f i := by
      by_contra! h
      exact hessential h
    have hright (x : ℕ) (hx : x ∈ P) (y : ℕ) (hy : y ∈ Q) (hxy : x + y = f i) :
        y = c := by
      by_contra hyc
      exact hnone ⟨x, hx, y, Finset.mem_erase.mpr ⟨hyc, hy⟩, hxy⟩
    obtain ⟨b, hb, y, hy, hby⟩ := hPQ i hi
    have hbc : b + c = f i := hright b hb y hy hby ▸ hby
    refine ⟨i, hi, b, hb, hbc, ?_⟩
    intro u hu v hv huv
    have hvc := hright u hu v hv huv
    exact ⟨by omega, hvc⟩

/-- Control the uniquely represented triangular targets in a cover minimal under deletions. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ B C : Finset ℕ,
    let I := range ((n+1)/2)
    let t := fun i : ℕ => i*(i+1)/2
    (∀ i ∈ I, t i ∈ B+C) →
    (∀ b ∈ B, ∃ i ∈ I, t i ∉ B.erase b+C) →
    (∀ c ∈ C, ∃ i ∈ I, t i ∉ B+C.erase c) →
    ((I.filter (fun i => (∃! b : ℕ, b ∈ B ∧ ∃ c ∈ C, b+c=t i))).card : ℝ) ≤
      (n:ℝ)^δ * (B.card+C.card)

/-- Control the multiply represented triangular targets in a cover minimal under deletions. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ B C : Finset ℕ,
    let I := range ((n+1)/2)
    let t := fun i : ℕ => i*(i+1)/2
    (∀ i ∈ I, t i ∈ B+C) →
    (∀ b ∈ B, ∃ i ∈ I, t i ∉ B.erase b+C) →
    (∀ c ∈ C, ∃ i ∈ I, t i ∉ B+C.erase c) →
    ((I.filter (fun i => ¬ (∃! b : ℕ, b ∈ B ∧ ∃ c ∈ C, b+c=t i))).card : ℝ) ≤
      (n:ℝ)^δ * (B.card+C.card)

theorem main : H1 → H2 → OMA.R_Green61_green_61_R1.H1 := by
  intro h₁ h₂ ε he
  have htend : Tendsto (fun n : ℕ => (n:ℝ)^(ε/2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < ε/2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h₁ (ε/2) (by positivity),h₂ (ε/2) (by positivity),
    (tendsto_atTop.mp htend) 4,eventually_ge_atTop 1] with n one many large hn A hc
  let I := range ((n+1)/2)
  let t := fun i : ℕ => i*(i+1)/2
  obtain ⟨P,Q,hcost,hproj⟩ := project_basis n A hc
  obtain ⟨B,C,hBP,hCQ,hcovers,hleft,hright⟩ := exists_irredundant_cover I t P Q
    (fun i hi => mem_add.mp (hproj i hi))
  have hcover : ∀ i ∈ I, t i ∈ B+C := fun i hi => mem_add.mpr (hcovers i hi)
  have hb (b : ℕ) (h : b ∈ B) : ∃ i ∈ I, t i ∉ B.erase b+C := by
    obtain ⟨i,hi,c,_,_,uniq⟩ := hleft b h
    refine ⟨i,hi,?_⟩
    intro hmem
    obtain ⟨x,hx,y,hy,hxy⟩ := mem_add.mp hmem
    exact (mem_erase.mp hx).1 (uniq x (mem_erase.mp hx).2 y hy hxy).1
  have hq (c : ℕ) (h : c ∈ C) : ∃ i ∈ I, t i ∉ B+C.erase c := by
    obtain ⟨i,hi,b,_,_,uniq⟩ := hright c h
    refine ⟨i,hi,?_⟩
    intro hmem
    obtain ⟨x,hx,y,hy,hxy⟩ := mem_add.mp hmem
    exact (mem_erase.mp hy).1 (uniq x hx y (mem_erase.mp hy).2 hxy).2
  let U := fun i => ∃! b : ℕ, b ∈ B ∧ ∃ c ∈ C, b+c=t i
  have hsplit : (I.filter U).card+(I.filter (fun i => ¬ U i)).card=I.card :=
    card_filter_add_card_filter_not ..
  have hu := one B C hcover hb hq
  have hm := many B C hcover hb hq
  have hu' : ((I.filter U).card:ℝ) ≤ (n:ℝ)^(ε/2)*(B.card+C.card) := hu
  have hm' : ((I.filter (fun i => ¬ U i)).card:ℝ) ≤ (n:ℝ)^(ε/2)*(B.card+C.card) := hm
  have hi : n ≤ 2*I.card := by simp only [I,card_range]; omega
  have hcnt : (n:ℝ) ≤ 4*(n:ℝ)^(ε/2)*((B.card:ℝ)+C.card) := by
    have h' : (n:ℝ) ≤ 2*(((I.filter U).card:ℝ)+(I.filter (fun i => ¬ U i)).card) := by
      exact_mod_cast (hsplit ▸ hi : n ≤ 2*((I.filter U).card+(I.filter (fun i => ¬ U i)).card))
    linarith
  have hcard : B.card+C.card ≤ A.card :=
    (Nat.add_le_add (card_le_card hBP) (card_le_card hCQ)).trans hcost
  have hnon : 0 < (n:ℝ) := by exact_mod_cast hn
  have hpow : (n:ℝ)^ε = (n:ℝ)^(ε/2)*(n:ℝ)^(ε/2) := by
    rw [← Real.rpow_add hnon]; congr 1; ring
  have hfinal : (n:ℝ) ≤ (n:ℝ)^ε*(A.card:ℝ) := calc
    _ ≤ _ := hcnt
    _ ≤ ((n:ℝ)^(ε/2)*(n:ℝ)^(ε/2))*(A.card:ℝ) := by gcongr; exact_mod_cast hcard
    _ = _ := by rw [hpow]
  rw [Real.rpow_sub hnon,Real.rpow_one,div_le_iff₀ (Real.rpow_pos_of_pos hnon _),mul_comm]
  exact hfinal
end OMA.R_Green61_green_61_R1_H1_R2