import OMAStatements.S_oeis_a010033

/-! The one-sided one-lie game (OEIS A010033) and the conjectures of M. F. Hasler.
The leading capacity equivalent is known from Cicalese–Mundici and Dumitriu–Spencer;
Spencer–Yan give a quantitative estimate. The proof below derives the capacity
estimate it needs from the game itself by a prefix strategy and a sixth moment.
The second difference is controlled by interpolating feasible first-round splits
and averaging the normalized differences in forward and backward windows. -/

/-! Cardinal states for the one-sided one-lie game. The statement and its set-valued
game definition are from the formalization by @Robertboy18. -/
namespace A010033Game

open OMA.S_oeis_a010033

/-- The question contains `x` candidates with no lie so far and `y` with a spent lie. -/
def Wins : ℕ → ℕ → ℕ → Prop
  | 0, u, v => u + v ≤ 1
  | q+1, u, v => ∃ x ≤ u, ∃ y ≤ v, Wins q x y ∧ Wins q (u-x) (v-y+x)

theorem wins_of_small (q : ℕ) {u v : ℕ} (h : u+v ≤ 1) : Wins q u v := by
  induction q generalizing u v with
  | zero => exact h
  | succ q ih =>
    exact ⟨0, Nat.zero_le _, 0, Nat.zero_le _, ih (by decide), by simpa using ih h⟩

private theorem wins_branches {m : ℕ} {A B : Finset (Fin m)} (h : Disjoint A B)
    (q : ℕ) (T : Finset (Fin m))
    (ih : ∀ A B : Finset (Fin m), Disjoint A B → (Determines q A B ↔ Wins q A.card B.card)) :
    (Determines q (A ∩ T) (B ∩ T) ∧
      Determines q (A \ T) ((B \ T) ∪ (A ∩ T))) ↔
     (Wins q (A ∩ T).card (B ∩ T).card ∧
      Wins q (A.card - (A ∩ T).card) (B.card - (B ∩ T).card + (A ∩ T).card)) := by
  have dy : Disjoint (A ∩ T) (B ∩ T) :=
    h.mono Finset.inter_subset_left Finset.inter_subset_left
  have dn : Disjoint (A \ T) ((B \ T) ∪ (A ∩ T)) := by
    apply Finset.disjoint_left.mpr
    intro z hz hmem
    obtain ⟨ha, hn⟩ := Finset.mem_sdiff.mp hz
    rcases Finset.mem_union.mp hmem with hb | hat
    · exact Finset.disjoint_left.mp h ha (Finset.mem_sdiff.mp hb).1
    · exact hn (Finset.mem_inter.mp hat).2
  have dd : Disjoint (B \ T) (A ∩ T) :=
    Finset.sdiff_disjoint.mono_right Finset.inter_subset_right
  rw [ih _ _ dy, ih _ _ dn, Finset.card_union_of_disjoint dd, Finset.card_sdiff,
    Finset.card_sdiff, Finset.inter_comm T A, Finset.inter_comm T B]

private theorem intersect_parts {m : ℕ} {A B X Y : Finset (Fin m)}
    (h : Disjoint A B) (hx : X ⊆ A) (hy : Y ⊆ B) : A ∩ (X ∪ Y) = X := by
  ext z
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · intro ⟨ha, hxy⟩
    rcases hxy with H | H
    · exact H
    · exact (Finset.disjoint_left.mp h ha (hy H)).elim
  · intro H
    exact ⟨hx H, Or.inl H⟩

theorem determines_iff_wins {m : ℕ} (q : ℕ) {A B : Finset (Fin m)}
    (h : Disjoint A B) : Determines q A B ↔ Wins q A.card B.card := by
  induction q generalizing A B with
  | zero => simp only [Determines, Wins, Finset.card_union_of_disjoint h]
  | succ q ih =>
    rw [Determines, Wins, Finset.card_union_of_disjoint h]
    constructor
    · rintro (hs | ⟨T, ht⟩)
      · exact wins_of_small (q+1) hs
      · exact ⟨_, Finset.card_le_card Finset.inter_subset_left, _,
          Finset.card_le_card Finset.inter_subset_left, (wins_branches h q T (fun _ _ H => ih H)).mp ht⟩
    · rintro ⟨x,hx,y,hy,hyes,hno⟩
      obtain ⟨X,hX,cX⟩ := Finset.exists_subset_card_eq hx
      obtain ⟨Y,hY,cY⟩ := Finset.exists_subset_card_eq hy
      have ha := intersect_parts h hX hY
      have hb : B ∩ (X ∪ Y) = Y := by rw [Finset.union_comm, intersect_parts h.symm hY hX]
      refine Or.inr ⟨X ∪ Y,(wins_branches h q _ (fun _ _ H => ih H)).mpr ?_⟩
      simpa only [ha,hb,cX,cY] using And.intro hyes hno

theorem initial_iff (q m : ℕ) :
    Determines q (Finset.univ : Finset (Fin m)) ∅ ↔ Wins q m 0 := by
  simpa using determines_iff_wins q (A := Finset.univ) (B := (∅ : Finset (Fin m))) (by simp)

theorem a_eq (q : ℕ) : a q = sSup {m : ℕ | Wins q m 0} := by
  unfold a
  congr 1
  ext m
  exact initial_iff q m

theorem wins_size_le {q u v : ℕ} (h : Wins q u v) : u + v ≤ 2^q := by
  induction q generalizing u v with
  | zero => exact h
  | succ q ih =>
    obtain ⟨x,hx,y,hy,hp,hn⟩ := h
    have hp' := ih hp
    have hn' := ih hn
    rw [pow_succ]
    omega

/-- Removing candidates, or changing an unused lie into a spent lie, only helps. -/
theorem wins_weaken {q u v u' v' : ℕ} (h : Wins q u v)
    (hu : u' ≤ u) (ht : u'+v' ≤ u+v) : Wins q u' v' := by
  induction q generalizing u v u' v' with
  | zero => exact ht.trans h
  | succ q ih =>
    obtain ⟨x,hx,y,hy,hp,hn⟩ := h
    refine ⟨min u' x, min_le_left _ _, min v' y, min_le_left _ _, ?_, ?_⟩
    · exact ih hp (min_le_right _ _) (add_le_add (min_le_right _ _) (min_le_right _ _))
    · apply ih hn <;> omega

theorem initial_wins_of_max (q : ℕ) : Wins q (a q) 0 := by
  rw [a_eq]
  apply Nat.sSup_mem (s := {m : ℕ | Wins q m 0})
  · exact ⟨0,wins_of_small q (by decide)⟩
  · refine ⟨2^q, ?_⟩
    intro m hm
    simpa using wins_size_le hm

theorem le_a_of_initial {q m : ℕ} (h : Wins q m 0) : m ≤ a q := by
  rw [a_eq]
  refine le_csSup ?_ h
  refine ⟨2^q, ?_⟩
  intro k hk
  simpa using wins_size_le hk

end A010033Game
namespace A010033Game

open OMA.S_oeis_a010033

/-- Largest fresh population which can be handled together with a full
    initial population of already-spent candidates. -/
noncomputable def cutoff (q : ℕ) := sSup {j : ℕ | Wins q j (a q)}

private theorem diagonal_bdd (q : ℕ) : BddAbove {j : ℕ | Wins q j (a q)} := by
  refine ⟨2^q, ?_⟩
  intro j hj
  have h := wins_size_le hj
  omega

theorem cutoff_wins (q : ℕ) : Wins q (cutoff q) (a q) := by
  apply Nat.sSup_mem (s := {j : ℕ | Wins q j (a q)})
  · exact ⟨0,wins_weaken (initial_wins_of_max q) (by omega) (by omega)⟩
  · exact diagonal_bdd q

theorem capacity_succ (q : ℕ) : a (q+1) = a q + cutoff q := by
  apply Nat.le_antisymm
  · obtain ⟨x,hx,y,hy,hyes,hno⟩ := initial_wins_of_max (q+1)
    have hy0 : y = 0 := by omega
    subst y
    have hxcap := le_a_of_initial hyes
    by_cases small : a (q+1) ≤ a q
    · omega
    · have hm : Wins q (a (q+1) - a q) (a q) := by
        apply wins_weaken hno <;> omega
      have hh : a (q+1) - a q ≤ cutoff q := le_csSup (diagonal_bdd q) hm
      omega
  · apply le_a_of_initial
    change ∃ x ≤ a q + cutoff q, ∃ y ≤ 0, Wins q x y ∧
      Wins q (a q + cutoff q - x) (0-y+x)
    exact ⟨a q, by omega, 0, le_rfl, initial_wins_of_max q, by simpa using cutoff_wins q⟩

theorem b_zero_iff_diagonal (q : ℕ) : b q = 0 ↔ Wins q (a q) (a q) := by
  have hcap : cutoff q ≤ a q :=
    le_a_of_initial (wins_weaken (cutoff_wins q) le_rfl (by omega))
  rw [b, capacity_succ, Nat.cast_add]
  constructor
  · intro h
    have he : cutoff q = a q := by omega
    simpa only [he] using cutoff_wins q
  · intro h
    have hh : a q ≤ cutoff q := le_csSup (diagonal_bdd q) h
    omega

end A010033Game
namespace A010033Game
open OMA.S_oeis_a010033

theorem two_slots {q u v : ℕ} (hw : Wins q u v) (hu : 2 ≤ u) :
    Wins q (u-1) (v+2) := by
  induction q generalizing u v with
  | zero => change u + v ≤ 1 at hw; omega
  | succ q ih =>
    obtain ⟨x,hx,y,hy,hyes,hno⟩ := hw
    by_cases h : x = 0
    · subst x
      refine ⟨0, by omega, y, by omega, hyes, ?_⟩
      simp only [Nat.sub_zero, Nat.add_zero] at hno ⊢
      have hh := ih hno hu
      convert hh using 1; omega
    · refine ⟨x-1, by omega, y+1, by omega, ?_, ?_⟩
      · apply wins_weaken hyes <;> omega
      · apply wins_weaken hno <;> omega

noncomputable def spare (q u : ℕ) := sSup {v : ℕ | Wins q u v}

theorem spare_spec {q u : ℕ} (hu : u ≤ a q) : Wins q u (spare q u) := by
  apply Nat.sSup_mem (s := {v : ℕ | Wins q u v})
  · exact ⟨0, wins_weaken (initial_wins_of_max q) hu (by omega)⟩
  · refine ⟨2^q, ?_⟩
    intro v hv
    have hh := wins_size_le hv
    omega

theorem le_spare {q u v : ℕ} (hw : Wins q u v) : v ≤ spare q u := by
  apply le_csSup _ hw
  refine ⟨2^q, ?_⟩
  intro v hv
  have hh := wins_size_le hv
  omega

theorem spare_drop {q u : ℕ} (hu : u ≤ a q) (h2 : 2 ≤ u) :
    spare q u + 2 ≤ spare q (u-1) :=
  le_spare (two_slots (spare_spec hu) h2)

/-- Every feasible split gives a lower bound; a maximizing split exists. -/
theorem spare_split_lower {q i j : ℕ} (hi : i ≤ a q) (hj : j ≤ a q)
    (h : i ≤ spare q j) :
    spare q i + spare q j - i ≤ spare (q+1) (i+j) := by
  apply le_spare
  refine ⟨i, by omega, spare q i, by omega, spare_spec hi, ?_⟩
  convert spare_spec hj using 1 <;> omega

theorem spare_split_attained {q u : ℕ} (hu : u ≤ a (q+1)) :
    ∃ i j, i+j=u ∧ i ≤ a q ∧ j ≤ a q ∧ i ≤ spare q j ∧
      spare (q+1) u = spare q i + spare q j - i := by
  obtain ⟨i,hi,y,hy,hY,hN⟩ := spare_spec hu
  have hA := le_a_of_initial (wins_weaken hY le_rfl (show i+0 ≤ i+y by omega))
  have hB := le_a_of_initial (wins_weaken hN le_rfl (show u-i+0 ≤ _ by omega))
  have H := le_spare hN
  have Y := le_spare hY
  have hOK : i ≤ spare q (u-i) := by omega
  have hLower := spare_split_lower hA hB hOK
  have heq : i + (u-i) = u := by omega
  rw [heq] at hLower
  exact ⟨i,u-i,heq,hA,hB,hOK,by omega⟩

theorem spare_drop_interval {q u l : ℕ} (hu : u ≤ a q) (hl : 1 ≤ l) (hlu : l ≤ u) :
    spare q u + 2*(u-l) ≤ spare q l := by
  induction u with
  | zero => omega
  | succ u ih =>
    by_cases h : l = u+1
    · subst l; simp
    · have hd := spare_drop hu (show 2 ≤ u+1 by omega)
      have hp := ih (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hd
      omega

theorem terminal_splits {q i j : ℕ} (he : i+j = a (q+1))
    (hi : i ≤ a q) (hj : j ≤ a q) (hf : i ≤ spare q j) :
    j = cutoff q ∨ j = cutoff q + 1 := by
  rw [capacity_succ] at he
  by_contra! h
  have hlt : cutoff q+1 ≤ j := by omega
  have hlow := spare_drop_interval hj (show 1 ≤ cutoff q+1 by omega) hlt
  have hnext : spare q (cutoff q+1) < a q := by
    by_contra! H
    have hw : Wins q (cutoff q+1) (a q) :=
      wins_weaken (spare_spec (le_trans hlt hj)) le_rfl (by omega)
    have hbad : cutoff q + 1 ≤ cutoff q := le_csSup (diagonal_bdd q) hw
    omega
  omega

end A010033Game

namespace A010033Game
open OMA.S_oeis_a010033

theorem spare_total_mono {q l u : ℕ} (hu : u ≤ a q) (hl : l ≤ u) :
    u + spare q u ≤ l + spare q l := by
  have H := le_spare (wins_weaken (spare_spec hu) hl
    (show l + (u-l+spare q u) ≤ u+spare q u by omega))
  omega

/-- Transport a feasible split across s additional candidates. -/
theorem transport {q i j s : ℕ} (hi : i ≤ a q) (hj : j ≤ a q)
    (hf : i ≤ spare q j) (hX : i+j+s ≤ a (q+1)) :
    ∃ I J, I+J=i+j+s ∧ I ≤ a q ∧ J ≤ a q ∧ I ≤ spare q J ∧
      i ≤ I ∧ I ≤ i+2*s ∧ J ≤ j+s ∧ j ≤ J+s := by
  obtain ⟨v,w,hs,hv,hw,hok,_⟩ := spare_split_attained hX
  let X := i+j+s
  have hlow : X-a q ≤ w := by dsimp [X]; omega
  have hlbound := spare_total_mono hw hlow
  have hwl : X ≤ (X-a q) + spare q (X-a q) := by dsimp [X] at *; omega
  let J := max (X-a q) (j-s)
  have hJ : X ≤ J + spare q J := by
    by_cases h : j-s ≤ X-a q
    · simpa only [J, max_eq_left h] using hwl
    · have hpos : 1 ≤ j-s := by omega
      have hd := spare_drop_interval hj hpos (Nat.sub_le j s)
      have hh : X ≤ (j-s) + spare q (j-s) := by dsimp [X]; omega
      simpa only [J, max_eq_right (by omega : X-a q ≤ j-s)] using hh
  have jbounds : J ≤ a q ∧ J ≤ X ∧ J ≤ j+s ∧ j ≤ J+s ∧ X-a q ≤ J := by
    dsimp [J,X] at *
    omega
  exact ⟨X-J,J,by dsimp [X] at *; omega,by omega,jbounds.1,by omega,
    by dsimp [X] at *; omega,by dsimp [X] at *; omega,jbounds.2.2.1,jbounds.2.2.2.1⟩

end A010033Game

namespace A010033Game
open OMA.S_oeis_a010033

theorem spare_holder (q x y : ℕ) (hxy : x ≤ y) (hy : y ≤ a q) :
    (spare q x : ℝ) - spare q y ≤ ((q : ℝ)+1) * Real.sqrt ((2:ℝ)^q * ((y:ℝ)-x)) := by
  induction q generalizing x y with
  | zero =>
    by_cases h : x=y
    · subst y; simp
    have hx := wins_size_le (spare_spec (le_trans hxy hy))
    have h1 : spare 0 x ≤ 1 := by simpa using (show spare 0 x ≤ 2^0 by omega)
    have hd : (x:ℝ)+1 ≤ y := by exact_mod_cast (show x+1 ≤ y by omega)
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_add]
    apply Real.le_sqrt_of_sq_le
    have hmono := spare_total_mono hy hxy
    have hs : spare 0 y ≤ spare 0 x := by omega
    have hle : (spare 0 x:ℝ) ≤ 1 := by exact_mod_cast h1
    have hge : (spare 0 y:ℝ) ≤ spare 0 x := by exact_mod_cast hs
    nlinarith [mul_nonneg (sub_nonneg.mpr hge) (show 0 ≤ 1-((spare 0 x:ℝ)-spare 0 y) by linarith [Nat.cast_nonneg (α:=ℝ) (spare 0 y)])]
  | succ q ih =>
    obtain ⟨i,j,hs,hi,hj,hf,he⟩ := spare_split_attained (le_trans hxy hy)
    obtain ⟨I,J,hS,hI,hJ,hF,hiI,hI2,hJ2,hj2⟩ := transport hi hj hf (s:=y-x) (by omega)
    have hl := spare_split_lower hI hJ hF
    have heY : I+J=y := by omega
    rw [heY] at hl
    have balance : spare (q+1) x + spare q I + spare q J + i ≤
      spare (q+1) y + spare q i + spare q j + I := by omega
    have bal := (show ((spare (q+1) x:ℝ) + spare q I + spare q J + i) ≤
      spare (q+1) y + (spare q i:ℝ) + spare q j + I by exact_mod_cast balance)
    let P : ℝ := 2^q
    let R := Real.sqrt (2*P*((y:ℝ)-x))
    have hP : 0 ≤ P := by dsimp [P]; positivity
    have d0 : (i:ℝ) ≤ I := by exact_mod_cast hiI
    have d2 : (I:ℝ) - i ≤ 2*((y:ℝ)-x) := by
      have H : I+2*x ≤ i+2*y := by omega
      exact_mod_cast (by linarith [show (I:ℝ)+2*x ≤ i+2*(y:ℝ) by exact_mod_cast H] : (I:ℝ)-i ≤ 2*((y:ℝ)-x))
    have boundI := wins_size_le (spare_spec hI)
    have dP : (I:ℝ)-i ≤ P := by
      have H : I ≤ 2^q := by omega
      have C : (I:ℝ) ≤ P := by dsimp [P]; exact_mod_cast H
      linarith [Nat.cast_nonneg (α:=ℝ) i]
    have extra : (I:ℝ)-i ≤ R := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [mul_le_mul dP d2 (sub_nonneg.mpr d0) hP]
    have hleft := ih i I hiI hI
    change (spare q i:ℝ)-spare q I ≤ _ * Real.sqrt (P*((I:ℝ)-i)) at hleft
    have hcoeff : 0 ≤ (q:ℝ)+1 := by positivity
    have both : (spare q i:ℝ)-spare q I + ((spare q j:ℝ)-spare q J) ≤ ((q:ℝ)+1)*R := by
      by_cases hg : j ≤ J
      · have hright := ih j J hg hJ
        change (spare q j:ℝ)-spare q J ≤ _ * Real.sqrt (P*((J:ℝ)-j)) at hright
        have d1 : (j:ℝ) ≤ J := by exact_mod_cast hg
        have total : (I:ℝ)+J+x = i+j+(y:ℝ) := by exact_mod_cast (show I+J+x=i+j+y by omega)
        have ab : Real.sqrt (P*((I:ℝ)-i)) + Real.sqrt (P*((J:ℝ)-j)) ≤ R := by
          apply Real.le_sqrt_of_sq_le
          nlinarith [Real.sq_sqrt (mul_nonneg hP (sub_nonneg.mpr d0)), Real.sq_sqrt (mul_nonneg hP (sub_nonneg.mpr d1)), sq_nonneg (Real.sqrt (P*((I:ℝ)-i)) - Real.sqrt (P*((J:ℝ)-j))), congrArg (P * ·) total]
        linarith [mul_le_mul_of_nonneg_left ab hcoeff]
      · have mono := spare_total_mono hj (show J≤j by omega)
        have hh : (spare q j:ℝ) ≤ spare q J := by exact_mod_cast (show spare q j ≤ spare q J by omega)
        have ab : Real.sqrt (P*((I:ℝ)-i)) ≤ R := Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left d2 hP])
        linarith [mul_le_mul_of_nonneg_left ab hcoeff]
    have rewriteP : (2:ℝ)^(q+1)=2*P := by simp [P,pow_succ,mul_comm]
    rw [rewriteP, Nat.cast_succ]
    change _ ≤ ((q:ℝ)+1+1)*R
    linarith

end A010033Game

namespace A010033Game
open OMA.S_oeis_a010033

theorem endpoint_step (q : ℕ) (hpos : cutoff q < a q) :
    (spare (q+1) (a (q+1)) : ℝ) ≤ spare q (a q) +
      ((q:ℝ)+1)*Real.sqrt ((2:ℝ)^q) := by
  obtain ⟨i,j,he,hi,hj,hf,hh⟩ := spare_split_attained (q:=q) (le_refl (a (q+1)))
  have hsmall : spare q (cutoff q+1) < a q := by
    by_contra! H
    have hwin := wins_weaken (spare_spec (q:=q) (u:=cutoff q+1) (by omega)) le_rfl
      (show (cutoff q+1) + a q ≤ (cutoff q+1) + spare q (cutoff q+1) by omega)
    have hd : cutoff q+1 ≤ cutoff q := le_csSup (diagonal_bdd q) hwin
    omega
  have adj (k : ℕ) (h : k+1 ≤ a q) :
      (spare q k : ℝ) - spare q (k+1) ≤ ((q:ℝ)+1)*Real.sqrt ((2:ℝ)^q) := by
    simpa using spare_holder q k (k+1) (by omega) h
  have cases := terminal_splits he hi hj hf
  rw [capacity_succ] at he
  rcases cases with hjm | hjm
  · subst j
    have : i = a q := by omega
    subst i
    have hn : spare (q+1) (a (q+1)) + spare q (cutoff q+1) ≤ spare q (a q) + spare q (cutoff q) := by omega
    have hr : (spare (q+1) (a (q+1)) : ℝ) + spare q (cutoff q+1) ≤ spare q (a q) + (spare q (cutoff q):ℝ) := by exact_mod_cast hn
    linarith [adj (cutoff q) (by omega)]
  · subst j
    have hoe : i+1 = a q := by omega
    have hn : spare (q+1) (a (q+1)) ≤ spare q i := by omega
    have hr : (spare (q+1) (a (q+1)):ℝ) ≤ spare q i := by exact_mod_cast hn
    have h := adj i (by omega)
    rw [hoe] at h
    linarith

end A010033Game
namespace A010033Game

open OMA.S_oeis_a010033

/-- Resolve a block first, then identify the candidate inside it. -/
theorem wins_blocks {q r u v m : ℕ} (h : Wins q u v) (hm : Wins r m 0) :
    Wins (r + q) (u*m) (v*m) := by
  induction q generalizing u v with
  | zero =>
    change u+v ≤ 1 at h
    have hh := Nat.mul_le_mul_right m h
    have ht : u*m + v*m ≤ m := by simpa [Nat.add_mul] using hh
    simpa using wins_weaken hm (show u*m ≤ m by omega)
      (show u*m + v*m ≤ m+0 by omega)
  | succ q ih =>
    obtain ⟨x,hx,y,hy,hyb,hnb⟩ := h
    refine ⟨x*m, Nat.mul_le_mul_right m hx, y*m, Nat.mul_le_mul_right m hy, ih hyb, ?_⟩
    simpa [Nat.sub_mul, Nat.add_mul] using ih hnb

theorem capacity_blocks (q r : ℕ) : a q * a r ≤ a (r+q) := by
  apply le_a_of_initial
  simpa using wins_blocks (initial_wins_of_max q) (initial_wins_of_max r)

theorem four_round_capacity : 6 ≤ a 4 := by
  apply le_a_of_initial
  exact ⟨3, by decide, 0, by decide, ⟨1, by decide, 0, by decide, (wins_of_small 2 (by decide)), ⟨1, by decide, 1, by decide, ⟨0, by decide, 1, by decide, (wins_of_small 0 (by decide)), (wins_of_small 0 (by decide))⟩, ⟨0, by decide, 1, by decide, (wins_of_small 0 (by decide)), (wins_of_small 0 (by decide))⟩⟩⟩, ⟨1, by decide, 3, by decide, ⟨0, by decide, 2, by decide, ⟨0, by decide, 1, by decide, (wins_of_small 0 (by decide)), (wins_of_small 0 (by decide))⟩, ⟨0, by decide, 1, by decide, (wins_of_small 0 (by decide)), (wins_of_small 0 (by decide))⟩⟩, ⟨1, by decide, 1, by decide, ⟨0, by decide, 1, by decide, (wins_of_small 0 (by decide)), (wins_of_small 0 (by decide))⟩, ⟨0, by decide, 1, by decide, (wins_of_small 0 (by decide)), (wins_of_small 0 (by decide))⟩⟩⟩⟩

theorem four_round_propagation (n : ℕ) : 6 * a n ≤ a (n+4) :=
  (Nat.mul_le_mul_right (a n) four_round_capacity).trans (capacity_blocks 4 n)

end A010033Game
namespace A010033Game
open OMA.S_oeis_a010033

def budget : ℕ → ℕ → ℕ
  | 0,k => k+1
  | q+1,0 => 2^(q+1)
  | q+1,k+1 => budget q k + budget q (k+1)

theorem budget_valid {q u v : ℕ} (h : Wins q u v) (k : ℕ) :
    (k+1)*u+v ≤ budget q k := by
  induction q generalizing u v k with
  | zero =>
    change u+v ≤ 1 at h
    change _ ≤ k+1
    rcases Nat.eq_zero_or_pos u with hu|hu
    · subst u; simp; omega
    · have hu' : u=1 := by omega
      have hv : v=0 := by omega
      simp [hu',hv]
  | succ q ih =>
    cases k with
    | zero => simpa [budget] using wins_size_le h
    | succ k =>
      obtain ⟨x,hx,y,hy,hyb,hnb⟩ := h
      have H := Nat.add_le_add (ih hyb k) (ih hnb (k+1))
      have ex : (k+1+1)*u = (k+1+1)*(u-x) + ((k+1)*x+x) := by
        conv_lhs => rw [← Nat.sub_add_cancel hx]
        rw [Nat.mul_add, Nat.add_mul (k+1) 1 x, one_mul]
      change _ ≤ budget q k + budget q (k+1)
      omega

theorem witness_split {q i j l r : ℕ} (hl : Wins q i l) (hr : Wins q j r)
    (hf : i ≤ r) : Wins (q+1) (i+j) (l+r-i) := by
  refine ⟨i, by omega, l, by omega, hl, ?_⟩
  convert hr using 1 <;> omega

theorem strict_from_budget {q u v : ℕ} (h : Wins q u v) (k : ℕ)
    (ht : budget q k < (k+1)*u+u) : 0 < b q := by
  have hl := le_a_of_initial (wins_weaken h le_rfl (show u+0 ≤ u+v by omega))
  have hc := le_a_of_initial (wins_weaken (cutoff_wins q) le_rfl
    (show cutoff q+0 ≤ cutoff q + a q by omega))
  have ne : b q ≠ 0 := by
    intro he
    have hw := (b_zero_iff_diagonal q).mp he
    have hd : Wins q u u := wins_weaken hw hl (by omega)
    exact (Nat.not_lt_of_ge (budget_valid hd k)) (by omega)
  unfold b at *
  rw [capacity_succ, Nat.cast_add] at *
  omega
private theorem w_0_0 : Wins 0 0 1 := by change _ + _ ≤ 1; decide
private theorem w_0_1 : Wins 0 1 0 := by change _ + _ ≤ 1; decide
private theorem w_1_0 : Wins 1 0 2 := witness_split w_0_0 w_0_0 (by decide)
private theorem w_1_1 : Wins 1 1 1 := witness_split w_0_0 w_0_1 (by decide)
private theorem w_2_0 : Wins 2 0 4 := witness_split w_1_0 w_1_0 (by decide)
private theorem w_2_1 : Wins 2 1 3 := witness_split w_1_0 w_1_1 (by decide)
private theorem w_2_2 : Wins 2 2 1 := witness_split w_1_1 w_1_1 (by decide)
private theorem w_3_0 : Wins 3 0 8 := witness_split w_2_0 w_2_0 (by decide)
private theorem w_3_1 : Wins 3 1 7 := witness_split w_2_0 w_2_1 (by decide)
private theorem w_3_2 : Wins 3 2 5 := witness_split w_2_1 w_2_1 (by decide)
private theorem w_3_3 : Wins 3 3 3 := witness_split w_2_1 w_2_2 (by decide)
private theorem w_4_0 : Wins 4 0 16 := witness_split w_3_0 w_3_0 (by decide)
private theorem w_4_1 : Wins 4 1 15 := witness_split w_3_0 w_3_1 (by decide)
private theorem w_4_2 : Wins 4 2 13 := witness_split w_3_1 w_3_1 (by decide)
private theorem w_4_3 : Wins 4 3 11 := witness_split w_3_1 w_3_2 (by decide)
private theorem w_4_4 : Wins 4 4 9 := witness_split w_3_1 w_3_3 (by decide)
private theorem w_4_5 : Wins 4 5 6 := witness_split w_3_2 w_3_3 (by decide)
private theorem w_4_6 : Wins 4 6 3 := witness_split w_3_3 w_3_3 (by decide)
private theorem w_5_0 : Wins 5 0 32 := witness_split w_4_0 w_4_0 (by decide)
private theorem w_5_1 : Wins 5 1 31 := witness_split w_4_0 w_4_1 (by decide)
private theorem w_5_2 : Wins 5 2 29 := witness_split w_4_1 w_4_1 (by decide)
private theorem w_5_3 : Wins 5 3 27 := witness_split w_4_1 w_4_2 (by decide)
private theorem w_5_4 : Wins 5 4 25 := witness_split w_4_1 w_4_3 (by decide)
private theorem w_5_5 : Wins 5 5 23 := witness_split w_4_1 w_4_4 (by decide)
private theorem w_5_6 : Wins 5 6 20 := witness_split w_4_2 w_4_4 (by decide)
private theorem w_5_7 : Wins 5 7 17 := witness_split w_4_3 w_4_4 (by decide)
private theorem w_5_8 : Wins 5 8 14 := witness_split w_4_4 w_4_4 (by decide)
private theorem w_5_9 : Wins 5 9 11 := witness_split w_4_4 w_4_5 (by decide)
private theorem w_5_10 : Wins 5 10 7 := witness_split w_4_5 w_4_5 (by decide)
private theorem w_6_0 : Wins 6 0 64 := witness_split w_5_0 w_5_0 (by decide)
private theorem w_6_1 : Wins 6 1 63 := witness_split w_5_0 w_5_1 (by decide)
private theorem w_6_3 : Wins 6 3 59 := witness_split w_5_1 w_5_2 (by decide)
private theorem w_6_4 : Wins 6 4 57 := witness_split w_5_1 w_5_3 (by decide)
private theorem w_6_5 : Wins 6 5 55 := witness_split w_5_1 w_5_4 (by decide)
private theorem w_6_6 : Wins 6 6 53 := witness_split w_5_1 w_5_5 (by decide)
private theorem w_6_8 : Wins 6 8 47 := witness_split w_5_3 w_5_5 (by decide)
private theorem w_6_9 : Wins 6 9 44 := witness_split w_5_4 w_5_5 (by decide)
private theorem w_6_10 : Wins 6 10 41 := witness_split w_5_5 w_5_5 (by decide)
private theorem w_6_11 : Wins 6 11 38 := witness_split w_5_5 w_5_6 (by decide)
private theorem w_6_12 : Wins 6 12 35 := witness_split w_5_5 w_5_7 (by decide)
private theorem w_6_13 : Wins 6 13 32 := witness_split w_5_5 w_5_8 (by decide)
private theorem w_6_14 : Wins 6 14 29 := witness_split w_5_5 w_5_9 (by decide)
private theorem w_6_15 : Wins 6 15 25 := witness_split w_5_6 w_5_9 (by decide)
private theorem w_6_16 : Wins 6 16 21 := witness_split w_5_7 w_5_9 (by decide)
private theorem w_6_17 : Wins 6 17 17 := witness_split w_5_8 w_5_9 (by decide)
private theorem w_6_19 : Wins 6 19 8 := witness_split w_5_10 w_5_9 (by decide)
private theorem w_7_0 : Wins 7 0 128 := witness_split w_6_0 w_6_0 (by decide)
private theorem w_7_1 : Wins 7 1 127 := witness_split w_6_0 w_6_1 (by decide)
private theorem w_7_4 : Wins 7 4 121 := witness_split w_6_1 w_6_3 (by decide)
private theorem w_7_5 : Wins 7 5 119 := witness_split w_6_1 w_6_4 (by decide)
private theorem w_7_7 : Wins 7 7 115 := witness_split w_6_1 w_6_6 (by decide)
private theorem w_7_10 : Wins 7 10 106 := witness_split w_6_4 w_6_6 (by decide)
private theorem w_7_11 : Wins 7 11 103 := witness_split w_6_5 w_6_6 (by decide)
private theorem w_7_12 : Wins 7 12 100 := witness_split w_6_6 w_6_6 (by decide)
private theorem w_7_14 : Wins 7 14 94 := witness_split w_6_6 w_6_8 (by decide)
private theorem w_7_17 : Wins 7 17 85 := witness_split w_6_6 w_6_11 (by decide)
private theorem w_7_18 : Wins 7 18 82 := witness_split w_6_6 w_6_12 (by decide)
private theorem w_7_19 : Wins 7 19 79 := witness_split w_6_6 w_6_13 (by decide)
private theorem w_7_20 : Wins 7 20 76 := witness_split w_6_6 w_6_14 (by decide)
private theorem w_7_23 : Wins 7 23 64 := witness_split w_6_9 w_6_14 (by decide)
private theorem w_7_24 : Wins 7 24 60 := witness_split w_6_10 w_6_14 (by decide)
private theorem w_7_25 : Wins 7 25 56 := witness_split w_6_11 w_6_14 (by decide)
private theorem w_7_26 : Wins 7 26 52 := witness_split w_6_12 w_6_14 (by decide)
private theorem w_7_27 : Wins 7 27 48 := witness_split w_6_13 w_6_14 (by decide)
private theorem w_7_28 : Wins 7 28 44 := witness_split w_6_14 w_6_14 (by decide)
private theorem w_7_29 : Wins 7 29 40 := witness_split w_6_14 w_6_15 (by decide)
private theorem w_7_30 : Wins 7 30 36 := witness_split w_6_14 w_6_16 (by decide)
private theorem w_7_31 : Wins 7 31 32 := witness_split w_6_14 w_6_17 (by decide)
private theorem w_7_34 : Wins 7 34 17 := witness_split w_6_17 w_6_17 (by decide)
private theorem w_8_0 : Wins 8 0 256 := witness_split w_7_0 w_7_0 (by decide)
private theorem w_8_1 : Wins 8 1 255 := witness_split w_7_0 w_7_1 (by decide)
private theorem w_8_5 : Wins 8 5 247 := witness_split w_7_1 w_7_4 (by decide)
private theorem w_8_6 : Wins 8 6 245 := witness_split w_7_1 w_7_5 (by decide)
private theorem w_8_8 : Wins 8 8 241 := witness_split w_7_1 w_7_7 (by decide)
private theorem w_8_17 : Wins 8 17 214 := witness_split w_7_7 w_7_10 (by decide)
private theorem w_8_18 : Wins 8 18 211 := witness_split w_7_7 w_7_11 (by decide)
private theorem w_8_19 : Wins 8 19 208 := witness_split w_7_7 w_7_12 (by decide)
private theorem w_8_25 : Wins 8 25 190 := witness_split w_7_7 w_7_18 (by decide)
private theorem w_8_26 : Wins 8 26 187 := witness_split w_7_7 w_7_19 (by decide)
private theorem w_8_27 : Wins 8 27 184 := witness_split w_7_7 w_7_20 (by decide)
private theorem w_8_30 : Wins 8 30 172 := witness_split w_7_10 w_7_20 (by decide)
private theorem w_8_31 : Wins 8 31 168 := witness_split w_7_11 w_7_20 (by decide)
private theorem w_8_34 : Wins 8 34 156 := witness_split w_7_14 w_7_20 (by decide)
private theorem w_8_37 : Wins 8 37 144 := witness_split w_7_17 w_7_20 (by decide)
private theorem w_8_38 : Wins 8 38 140 := witness_split w_7_18 w_7_20 (by decide)
private theorem w_8_40 : Wins 8 40 132 := witness_split w_7_20 w_7_20 (by decide)
private theorem w_8_43 : Wins 8 43 120 := witness_split w_7_20 w_7_23 (by decide)
private theorem w_8_46 : Wins 8 46 108 := witness_split w_7_20 w_7_26 (by decide)
private theorem w_8_48 : Wins 8 48 100 := witness_split w_7_20 w_7_28 (by decide)
private theorem w_8_49 : Wins 8 49 96 := witness_split w_7_20 w_7_29 (by decide)
private theorem w_8_51 : Wins 8 51 88 := witness_split w_7_20 w_7_31 (by decide)
private theorem w_8_54 : Wins 8 54 73 := witness_split w_7_23 w_7_31 (by decide)
private theorem w_8_55 : Wins 8 55 68 := witness_split w_7_24 w_7_31 (by decide)
private theorem w_8_56 : Wins 8 56 63 := witness_split w_7_25 w_7_31 (by decide)
private theorem w_8_57 : Wins 8 57 58 := witness_split w_7_26 w_7_31 (by decide)
private theorem w_8_58 : Wins 8 58 53 := witness_split w_7_27 w_7_31 (by decide)
private theorem w_8_61 : Wins 8 61 38 := witness_split w_7_30 w_7_31 (by decide)
private theorem w_9_0 : Wins 9 0 512 := witness_split w_8_0 w_8_0 (by decide)
private theorem w_9_1 : Wins 9 1 511 := witness_split w_8_0 w_8_1 (by decide)
private theorem w_9_9 : Wins 9 9 495 := witness_split w_8_1 w_8_8 (by decide)
private theorem w_9_13 : Wins 9 13 483 := witness_split w_8_5 w_8_8 (by decide)
private theorem w_9_14 : Wins 9 14 480 := witness_split w_8_6 w_8_8 (by decide)
private theorem w_9_35 : Wins 9 35 417 := witness_split w_8_8 w_8_27 (by decide)
private theorem w_9_44 : Wins 9 44 381 := witness_split w_8_17 w_8_27 (by decide)
private theorem w_9_45 : Wins 9 45 377 := witness_split w_8_18 w_8_27 (by decide)
private theorem w_9_46 : Wins 9 46 373 := witness_split w_8_19 w_8_27 (by decide)
private theorem w_9_52 : Wins 9 52 349 := witness_split w_8_25 w_8_27 (by decide)
private theorem w_9_53 : Wins 9 53 345 := witness_split w_8_26 w_8_27 (by decide)
private theorem w_9_57 : Wins 9 57 329 := witness_split w_8_27 w_8_30 (by decide)
private theorem w_9_61 : Wins 9 61 313 := witness_split w_8_27 w_8_34 (by decide)
private theorem w_9_65 : Wins 9 65 297 := witness_split w_8_27 w_8_38 (by decide)
private theorem w_9_70 : Wins 9 70 277 := witness_split w_8_27 w_8_43 (by decide)
private theorem w_9_73 : Wins 9 73 265 := witness_split w_8_27 w_8_46 (by decide)
private theorem w_9_75 : Wins 9 75 257 := witness_split w_8_27 w_8_48 (by decide)
private theorem w_9_76 : Wins 9 76 253 := witness_split w_8_27 w_8_49 (by decide)
private theorem w_9_78 : Wins 9 78 245 := witness_split w_8_27 w_8_51 (by decide)
private theorem w_9_81 : Wins 9 81 230 := witness_split w_8_30 w_8_51 (by decide)
private theorem w_9_82 : Wins 9 82 225 := witness_split w_8_31 w_8_51 (by decide)
private theorem w_9_88 : Wins 9 88 195 := witness_split w_8_37 w_8_51 (by decide)
private theorem w_9_89 : Wins 9 89 190 := witness_split w_8_38 w_8_51 (by decide)
private theorem w_9_91 : Wins 9 91 180 := witness_split w_8_40 w_8_51 (by decide)
private theorem w_9_99 : Wins 9 99 140 := witness_split w_8_48 w_8_51 (by decide)
private theorem w_9_105 : Wins 9 105 110 := witness_split w_8_51 w_8_54 (by decide)
private theorem w_9_106 : Wins 9 106 105 := witness_split w_8_51 w_8_55 (by decide)
private theorem w_9_107 : Wins 9 107 100 := witness_split w_8_51 w_8_56 (by decide)
private theorem w_9_109 : Wins 9 109 90 := witness_split w_8_51 w_8_58 (by decide)
private theorem w_9_114 : Wins 9 114 59 := witness_split w_8_57 w_8_57 (by decide)
private theorem w_10_0 : Wins 10 0 1024 := witness_split w_9_0 w_9_0 (by decide)
private theorem w_10_1 : Wins 10 1 1023 := witness_split w_9_0 w_9_1 (by decide)
private theorem w_10_10 : Wins 10 10 1005 := witness_split w_9_1 w_9_9 (by decide)
private theorem w_10_44 : Wins 10 44 903 := witness_split w_9_9 w_9_35 (by decide)
private theorem w_10_48 : Wins 10 48 887 := witness_split w_9_13 w_9_35 (by decide)
private theorem w_10_49 : Wins 10 49 883 := witness_split w_9_14 w_9_35 (by decide)
private theorem w_10_100 : Wins 10 100 679 := witness_split w_9_35 w_9_65 (by decide)
private theorem w_10_111 : Wins 10 111 635 := witness_split w_9_35 w_9_76 (by decide)
private theorem w_10_113 : Wins 10 113 627 := witness_split w_9_35 w_9_78 (by decide)
private theorem w_10_122 : Wins 10 122 582 := witness_split w_9_44 w_9_78 (by decide)
private theorem w_10_123 : Wins 10 123 577 := witness_split w_9_45 w_9_78 (by decide)
private theorem w_10_124 : Wins 10 124 572 := witness_split w_9_46 w_9_78 (by decide)
private theorem w_10_130 : Wins 10 130 542 := witness_split w_9_52 w_9_78 (by decide)
private theorem w_10_131 : Wins 10 131 537 := witness_split w_9_53 w_9_78 (by decide)
private theorem w_10_135 : Wins 10 135 517 := witness_split w_9_57 w_9_78 (by decide)
private theorem w_10_139 : Wins 10 139 497 := witness_split w_9_61 w_9_78 (by decide)
private theorem w_10_148 : Wins 10 148 452 := witness_split w_9_70 w_9_78 (by decide)
private theorem w_10_151 : Wins 10 151 437 := witness_split w_9_73 w_9_78 (by decide)
private theorem w_10_153 : Wins 10 153 427 := witness_split w_9_75 w_9_78 (by decide)
private theorem w_10_169 : Wins 10 169 347 := witness_split w_9_78 w_9_91 (by decide)
private theorem w_10_177 : Wins 10 177 307 := witness_split w_9_78 w_9_99 (by decide)
private theorem w_10_184 : Wins 10 184 272 := witness_split w_9_78 w_9_106 (by decide)
private theorem w_10_185 : Wins 10 185 267 := witness_split w_9_78 w_9_107 (by decide)
private theorem w_10_187 : Wins 10 187 257 := witness_split w_9_78 w_9_109 (by decide)
private theorem w_10_190 : Wins 10 190 239 := witness_split w_9_81 w_9_109 (by decide)
private theorem w_10_191 : Wins 10 191 233 := witness_split w_9_82 w_9_109 (by decide)
private theorem w_10_197 : Wins 10 197 197 := witness_split w_9_88 w_9_109 (by decide)
private theorem w_10_198 : Wins 10 198 191 := witness_split w_9_89 w_9_109 (by decide)
private theorem w_10_212 : Wins 10 212 103 := witness_split w_9_107 w_9_105 (by decide)
private theorem w_11_0 : Wins 11 0 2048 := witness_split w_10_0 w_10_0 (by decide)
private theorem w_11_1 : Wins 11 1 2047 := witness_split w_10_0 w_10_1 (by decide)
private theorem w_11_11 : Wins 11 11 2027 := witness_split w_10_1 w_10_10 (by decide)
private theorem w_11_54 : Wins 11 54 1898 := witness_split w_10_10 w_10_44 (by decide)
private theorem w_11_92 : Wins 11 92 1746 := witness_split w_10_44 w_10_48 (by decide)
private theorem w_11_93 : Wins 11 93 1742 := witness_split w_10_44 w_10_49 (by decide)
private theorem w_11_157 : Wins 11 157 1486 := witness_split w_10_44 w_10_113 (by decide)
private theorem w_11_213 : Wins 11 213 1206 := witness_split w_10_100 w_10_113 (by decide)
private theorem w_11_224 : Wins 11 224 1151 := witness_split w_10_111 w_10_113 (by decide)
private theorem w_11_244 : Wins 11 244 1051 := witness_split w_10_113 w_10_131 (by decide)
private theorem w_11_248 : Wins 11 248 1031 := witness_split w_10_113 w_10_135 (by decide)
private theorem w_11_261 : Wins 11 261 966 := witness_split w_10_113 w_10_148 (by decide)
private theorem w_11_282 : Wins 11 282 861 := witness_split w_10_113 w_10_169 (by decide)
private theorem w_11_300 : Wins 11 300 771 := witness_split w_10_113 w_10_187 (by decide)
private theorem w_11_309 : Wins 11 309 717 := witness_split w_10_122 w_10_187 (by decide)
private theorem w_11_310 : Wins 11 310 711 := witness_split w_10_123 w_10_187 (by decide)
private theorem w_11_311 : Wins 11 311 705 := witness_split w_10_124 w_10_187 (by decide)
private theorem w_11_317 : Wins 11 317 669 := witness_split w_10_130 w_10_187 (by decide)
private theorem w_11_326 : Wins 11 326 615 := witness_split w_10_139 w_10_187 (by decide)
private theorem w_11_338 : Wins 11 338 543 := witness_split w_10_151 w_10_187 (by decide)
private theorem w_11_340 : Wins 11 340 531 := witness_split w_10_153 w_10_187 (by decide)
private theorem w_11_356 : Wins 11 356 435 := witness_split w_10_169 w_10_187 (by decide)
private theorem w_11_364 : Wins 11 364 387 := witness_split w_10_177 w_10_187 (by decide)
private theorem w_11_371 : Wins 11 371 345 := witness_split w_10_184 w_10_187 (by decide)
private theorem w_11_372 : Wins 11 372 339 := witness_split w_10_185 w_10_187 (by decide)
private theorem w_11_377 : Wins 11 377 309 := witness_split w_10_187 w_10_190 (by decide)
private theorem w_11_378 : Wins 11 378 303 := witness_split w_10_187 w_10_191 (by decide)
private theorem w_11_385 : Wins 11 385 261 := witness_split w_10_187 w_10_198 (by decide)
private theorem w_11_394 : Wins 11 394 197 := witness_split w_10_197 w_10_197 (by decide)
private theorem w_12_0 : Wins 12 0 4096 := witness_split w_11_0 w_11_0 (by decide)
private theorem w_12_1 : Wins 12 1 4095 := witness_split w_11_0 w_11_1 (by decide)
private theorem w_12_12 : Wins 12 12 4073 := witness_split w_11_1 w_11_11 (by decide)
private theorem w_12_65 : Wins 12 65 3914 := witness_split w_11_11 w_11_54 (by decide)
private theorem w_12_146 : Wins 12 146 3590 := witness_split w_11_54 w_11_92 (by decide)
private theorem w_12_211 : Wins 12 211 3330 := witness_split w_11_54 w_11_157 (by decide)
private theorem w_12_250 : Wins 12 250 3135 := witness_split w_11_93 w_11_157 (by decide)
private theorem w_12_381 : Wins 12 381 2480 := witness_split w_11_157 w_11_224 (by decide)
private theorem w_12_401 : Wins 12 401 2380 := witness_split w_11_157 w_11_244 (by decide)
private theorem w_12_439 : Wins 12 439 2190 := witness_split w_11_157 w_11_282 (by decide)
private theorem w_12_457 : Wins 12 457 2100 := witness_split w_11_157 w_11_300 (by decide)
private theorem w_12_513 : Wins 12 513 1764 := witness_split w_11_213 w_11_300 (by decide)
private theorem w_12_548 : Wins 12 548 1554 := witness_split w_11_248 w_11_300 (by decide)
private theorem w_12_561 : Wins 12 561 1476 := witness_split w_11_261 w_11_300 (by decide)
private theorem w_12_609 : Wins 12 609 1188 := witness_split w_11_300 w_11_309 (by decide)
private theorem w_12_610 : Wins 12 610 1182 := witness_split w_11_300 w_11_310 (by decide)
private theorem w_12_611 : Wins 12 611 1176 := witness_split w_11_300 w_11_311 (by decide)
private theorem w_12_617 : Wins 12 617 1140 := witness_split w_11_300 w_11_317 (by decide)
private theorem w_12_626 : Wins 12 626 1086 := witness_split w_11_300 w_11_326 (by decide)
private theorem w_12_638 : Wins 12 638 1014 := witness_split w_11_300 w_11_338 (by decide)
private theorem w_12_640 : Wins 12 640 1002 := witness_split w_11_300 w_11_340 (by decide)
private theorem w_12_656 : Wins 12 656 906 := witness_split w_11_300 w_11_356 (by decide)
private theorem w_12_671 : Wins 12 671 816 := witness_split w_11_300 w_11_371 (by decide)
private theorem w_12_678 : Wins 12 678 774 := witness_split w_11_300 w_11_378 (by decide)
private theorem w_12_686 : Wins 12 686 717 := witness_split w_11_309 w_11_377 (by decide)
private theorem w_12_710 : Wins 12 710 544 := witness_split w_11_338 w_11_372 (by decide)
private theorem w_12_749 : Wins 12 749 263 := witness_split w_11_385 w_11_364 (by decide)
private theorem w_13_0 : Wins 13 0 8192 := witness_split w_12_0 w_12_0 (by decide)
private theorem w_13_1 : Wins 13 1 8191 := witness_split w_12_0 w_12_1 (by decide)
private theorem w_13_13 : Wins 13 13 8167 := witness_split w_12_1 w_12_12 (by decide)
private theorem w_13_77 : Wins 13 77 7975 := witness_split w_12_12 w_12_65 (by decide)
private theorem w_13_276 : Wins 13 276 7179 := witness_split w_12_65 w_12_211 (by decide)
private theorem w_13_357 : Wins 13 357 6774 := witness_split w_12_146 w_12_211 (by decide)
private theorem w_13_650 : Wins 13 650 5309 := witness_split w_12_211 w_12_439 (by decide)
private theorem w_13_668 : Wins 13 668 5219 := witness_split w_12_211 w_12_457 (by decide)
private theorem w_13_707 : Wins 13 707 4985 := witness_split w_12_250 w_12_457 (by decide)
private theorem w_13_838 : Wins 13 838 4199 := witness_split w_12_381 w_12_457 (by decide)
private theorem w_13_858 : Wins 13 858 4079 := witness_split w_12_401 w_12_457 (by decide)
private theorem w_13_1005 : Wins 13 1005 3197 := witness_split w_12_457 w_12_548 (by decide)
private theorem w_13_1018 : Wins 13 1018 3119 := witness_split w_12_457 w_12_561 (by decide)
private theorem w_13_1083 : Wins 13 1083 2729 := witness_split w_12_457 w_12_626 (by decide)
private theorem w_13_1135 : Wins 13 1135 2417 := witness_split w_12_457 w_12_678 (by decide)
private theorem w_13_1191 : Wins 13 1191 2025 := witness_split w_12_513 w_12_678 (by decide)
private theorem w_13_1287 : Wins 13 1287 1353 := witness_split w_12_609 w_12_678 (by decide)
private theorem w_13_1288 : Wins 13 1288 1346 := witness_split w_12_610 w_12_678 (by decide)
private theorem w_13_1289 : Wins 13 1289 1339 := witness_split w_12_611 w_12_678 (by decide)
private theorem w_13_1295 : Wins 13 1295 1297 := witness_split w_12_617 w_12_678 (by decide)
private theorem w_13_1316 : Wins 13 1316 1150 := witness_split w_12_638 w_12_678 (by decide)
private theorem w_13_1318 : Wins 13 1318 1136 := witness_split w_12_640 w_12_678 (by decide)
private theorem w_13_1334 : Wins 13 1334 1024 := witness_split w_12_656 w_12_678 (by decide)
private theorem w_13_1349 : Wins 13 1349 919 := witness_split w_12_671 w_12_678 (by decide)
private theorem w_13_1396 : Wins 13 1396 551 := witness_split w_12_710 w_12_686 (by decide)
private theorem w_14_1 : Wins 14 1 16383 := witness_split w_13_0 w_13_1 (by decide)
private theorem w_14_14 : Wins 14 14 16357 := witness_split w_13_1 w_13_13 (by decide)
private theorem w_14_90 : Wins 14 90 16129 := witness_split w_13_13 w_13_77 (by decide)
private theorem w_14_353 : Wins 14 353 15077 := witness_split w_13_77 w_13_276 (by decide)
private theorem w_14_926 : Wins 14 926 12212 := witness_split w_13_276 w_13_650 (by decide)
private theorem w_14_944 : Wins 14 944 12122 := witness_split w_13_276 w_13_668 (by decide)
private theorem w_14_1025 : Wins 14 1025 11636 := witness_split w_13_357 w_13_668 (by decide)
private theorem w_14_1506 : Wins 14 1506 8750 := witness_split w_13_668 w_13_838 (by decide)
private theorem w_14_1803 : Wins 14 1803 6968 := witness_split w_13_668 w_13_1135 (by decide)
private theorem w_14_1842 : Wins 14 1842 6695 := witness_split w_13_707 w_13_1135 (by decide)
private theorem w_14_1993 : Wins 14 1993 5638 := witness_split w_13_858 w_13_1135 (by decide)
private theorem w_14_2140 : Wins 14 2140 4609 := witness_split w_13_1005 w_13_1135 (by decide)
private theorem w_14_2153 : Wins 14 2153 4518 := witness_split w_13_1018 w_13_1135 (by decide)
private theorem w_14_2218 : Wins 14 2218 4063 := witness_split w_13_1083 w_13_1135 (by decide)
private theorem w_14_2326 : Wins 14 2326 3307 := witness_split w_13_1135 w_13_1191 (by decide)
private theorem w_14_2423 : Wins 14 2423 2628 := witness_split w_13_1135 w_13_1288 (by decide)
private theorem w_14_2430 : Wins 14 2430 2579 := witness_split w_13_1135 w_13_1295 (by decide)
private theorem w_14_2451 : Wins 14 2451 2432 := witness_split w_13_1135 w_13_1316 (by decide)
private theorem w_14_2453 : Wins 14 2453 2418 := witness_split w_13_1135 w_13_1318 (by decide)
private theorem w_14_2623 : Wins 14 2623 1029 := witness_split w_13_1334 w_13_1289 (by decide)
private theorem w_14_2636 : Wins 14 2636 923 := witness_split w_13_1349 w_13_1287 (by decide)
private theorem w_15_15 : Wins 15 15 32739 := witness_split w_14_1 w_14_14 (by decide)
private theorem w_15_104 : Wins 15 104 32472 := witness_split w_14_14 w_14_90 (by decide)
private theorem w_15_443 : Wins 15 443 31116 := witness_split w_14_90 w_14_353 (by decide)
private theorem w_15_1297 : Wins 15 1297 26846 := witness_split w_14_353 w_14_944 (by decide)
private theorem w_15_1870 : Wins 15 1870 23408 := witness_split w_14_926 w_14_944 (by decide)
private theorem w_15_1969 : Wins 15 1969 22814 := witness_split w_14_944 w_14_1025 (by decide)
private theorem w_15_2450 : Wins 15 2450 19928 := witness_split w_14_944 w_14_1506 (by decide)
private theorem w_15_2747 : Wins 15 2747 18146 := witness_split w_14_944 w_14_1803 (by decide)
private theorem w_15_3645 : Wins 15 3645 11860 := witness_split w_14_1803 w_14_1842 (by decide)
private theorem w_15_4256 : Wins 15 4256 7583 := witness_split w_14_1803 w_14_2453 (by decide)
private theorem w_15_4446 : Wins 15 4446 6063 := witness_split w_14_1993 w_14_2453 (by decide)
private theorem w_15_4593 : Wins 15 4593 4887 := witness_split w_14_2140 w_14_2453 (by decide)
private theorem w_15_4606 : Wins 15 4606 4783 := witness_split w_14_2153 w_14_2453 (by decide)
private theorem w_15_4671 : Wins 15 4671 4263 := witness_split w_14_2218 w_14_2453 (by decide)
private theorem w_15_4779 : Wins 15 4779 3399 := witness_split w_14_2326 w_14_2453 (by decide)
private theorem w_15_4881 : Wins 15 4881 2581 := witness_split w_14_2430 w_14_2451 (by decide)
private theorem w_15_5046 : Wins 15 5046 1034 := witness_split w_14_2623 w_14_2423 (by decide)
private theorem w_16_119 : Wins 16 119 65196 := witness_split w_15_15 w_15_104 (by decide)
private theorem w_16_547 : Wins 16 547 63484 := witness_split w_15_104 w_15_443 (by decide)
private theorem w_16_1740 : Wins 16 1740 57519 := witness_split w_15_443 w_15_1297 (by decide)
private theorem w_16_3747 : Wins 16 3747 45477 := witness_split w_15_1297 w_15_2450 (by decide)
private theorem w_16_4044 : Wins 16 4044 43695 := witness_split w_15_1297 w_15_2747 (by decide)
private theorem w_16_4617 : Wins 16 4617 39684 := witness_split w_15_1870 w_15_2747 (by decide)
private theorem w_16_4716 : Wins 16 4716 38991 := witness_split w_15_1969 w_15_2747 (by decide)
private theorem w_16_6392 : Wins 16 6392 27259 := witness_split w_15_2747 w_15_3645 (by decide)
private theorem w_16_7003 : Wins 16 7003 22982 := witness_split w_15_2747 w_15_4256 (by decide)
private theorem w_16_8702 : Wins 16 8702 9390 := witness_split w_15_4256 w_15_4446 (by decide)
private theorem w_16_8927 : Wins 16 8927 7590 := witness_split w_15_4256 w_15_4671 (by decide)
private theorem w_16_9385 : Wins 16 9385 3403 := witness_split w_15_4779 w_15_4606 (by decide)
private theorem w_16_9474 : Wins 16 9474 2587 := witness_split w_15_4881 w_15_4593 (by decide)
private theorem w_17_666 : Wins 17 666 128561 := witness_split w_16_119 w_16_547 (by decide)
private theorem w_17_2287 : Wins 17 2287 120456 := witness_split w_16_547 w_16_1740 (by decide)
private theorem w_17_5784 : Wins 17 5784 99474 := witness_split w_16_1740 w_16_4044 (by decide)
private theorem w_17_7791 : Wins 17 7791 85425 := witness_split w_16_3747 w_16_4044 (by decide)
private theorem w_17_8661 : Wins 17 8661 79335 := witness_split w_16_4044 w_16_4617 (by decide)
private theorem w_17_11047 : Wins 17 11047 62633 := witness_split w_16_4044 w_16_7003 (by decide)
private theorem w_17_11719 : Wins 17 11719 57257 := witness_split w_16_4716 w_16_7003 (by decide)
private theorem w_17_13395 : Wins 17 13395 43849 := witness_split w_16_6392 w_16_7003 (by decide)
private theorem w_17_15930 : Wins 17 15930 23569 := witness_split w_16_7003 w_16_8927 (by decide)
private theorem w_17_18087 : Wins 17 18087 3408 := witness_split w_16_9385 w_16_8702 (by decide)
private theorem w_18_2953 : Wins 18 2953 248351 := witness_split w_17_666 w_17_2287 (by decide)
private theorem w_18_8071 : Wins 18 8071 217643 := witness_split w_17_2287 w_17_5784 (by decide)
private theorem w_18_13575 : Wins 18 13575 179115 := witness_split w_17_5784 w_17_7791 (by decide)
private theorem w_18_16831 : Wins 18 16831 156323 := witness_split w_17_5784 w_17_11047 (by decide)
private theorem w_18_19708 : Wins 18 19708 133307 := witness_split w_17_8661 w_17_11047 (by decide)
private theorem w_18_24442 : Wins 18 24442 95435 := witness_split w_17_11047 w_17_13395 (by decide)
private theorem w_18_27649 : Wins 18 27649 69107 := witness_split w_17_11719 w_17_15930 (by decide)
private theorem w_19_11024 : Wins 19 11024 463041 := witness_split w_18_2953 w_18_8071 (by decide)
private theorem w_19_24902 : Wins 19 24902 365895 := witness_split w_18_8071 w_18_16831 (by decide)
private theorem w_19_30406 : Wins 19 30406 321863 := witness_split w_18_13575 w_18_16831 (by decide)
private theorem w_19_36539 : Wins 19 36539 272799 := witness_split w_18_16831 w_18_19708 (by decide)
private theorem w_19_41273 : Wins 19 41273 234927 := witness_split w_18_16831 w_18_24442 (by decide)
private theorem w_20_35926 : Wins 20 35926 817912 := witness_split w_19_11024 w_19_24902 (by decide)
private theorem w_20_55308 : Wins 20 55308 662856 := witness_split w_19_24902 w_19_30406 (by decide)
private theorem w_20_61441 : Wins 20 61441 613792 := witness_split w_19_24902 w_19_36539 (by decide)
private theorem w_21_91234 : Wins 21 91234 1444842 := witness_split w_20_35926 w_20_55308 (by decide)
theorem finite_positive_0 : 0 < b 0 := strict_from_budget w_0_1 0 (by decide)
theorem finite_positive_2 : 0 < b 2 := strict_from_budget w_2_2 1 (by decide)
theorem finite_positive_4 : 0 < b 4 := strict_from_budget w_4_6 1 (by decide)
theorem finite_positive_5 : 0 < b 5 := strict_from_budget w_5_10 2 (by decide)
theorem finite_positive_6 : 0 < b 6 := strict_from_budget w_6_19 2 (by decide)
theorem finite_positive_7 : 0 < b 7 := strict_from_budget w_7_34 3 (by decide)
theorem finite_positive_8 : 0 < b 8 := strict_from_budget w_8_61 3 (by decide)
theorem finite_positive_9 : 0 < b 9 := strict_from_budget w_9_114 3 (by decide)
theorem finite_positive_10 : 0 < b 10 := strict_from_budget w_10_212 4 (by decide)
theorem finite_positive_11 : 0 < b 11 := strict_from_budget w_11_394 4 (by decide)
theorem finite_positive_12 : 0 < b 12 := strict_from_budget w_12_749 4 (by decide)
theorem finite_positive_13 : 0 < b 13 := strict_from_budget w_13_1396 5 (by decide)
theorem finite_positive_14 : 0 < b 14 := strict_from_budget w_14_2636 5 (by decide)
theorem finite_positive_15 : 0 < b 15 := strict_from_budget w_15_5046 6 (by decide)
theorem finite_positive_16 : 0 < b 16 := strict_from_budget w_16_9474 6 (by decide)
theorem finite_positive_17 : 0 < b 17 := strict_from_budget w_17_18087 6 (by decide)
theorem growth_base_18 : 27649 ≤ a 18 := le_a_of_initial (wins_weaken w_18_27649 le_rfl (by decide))
theorem growth_base_19 : 41273 ≤ a 19 := le_a_of_initial (wins_weaken w_19_41273 le_rfl (by decide))
theorem growth_base_20 : 61441 ≤ a 20 := le_a_of_initial (wins_weaken w_20_61441 le_rfl (by decide))
theorem growth_base_21 : 91234 ≤ a 21 := le_a_of_initial (wins_weaken w_21_91234 le_rfl (by decide))
end A010033Game
namespace A010033Game
open OMA.S_oeis_a010033
private noncomputable def G (n : ℕ) : ℝ := 3*(n:ℝ)*Real.sqrt ((2:ℝ)^n)
private theorem growth (n : ℕ) (hn : 18 ≤ n) : G n < a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 22
    · interval_cases n
      · have hu : (27649:ℝ) ≤ a 18 := by exact_mod_cast growth_base_18
        have hs : Real.sqrt ((2:ℝ)^18) < 27649/54 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
        dsimp [G]; norm_num only [Nat.cast_ofNat]; linarith
      · have hu : (41273:ℝ) ≤ a 19 := by exact_mod_cast growth_base_19
        have hs : Real.sqrt ((2:ℝ)^19) < 41273/57 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
        dsimp [G]; norm_num only [Nat.cast_ofNat]; linarith
      · have hu : (61441:ℝ) ≤ a 20 := by exact_mod_cast growth_base_20
        have hs : Real.sqrt ((2:ℝ)^20) < 61441/60 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
        dsimp [G]; norm_num only [Nat.cast_ofNat]; linarith
      · have hu : (91234:ℝ) ≤ a 21 := by exact_mod_cast growth_base_21
        have hs : Real.sqrt ((2:ℝ)^21) < 91234/63 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
        dsimp [G]; norm_num only [Nat.cast_ofNat]; linarith
    · let m := n-4
      have he : n=m+4 := by dsimp [m]; omega
      have hm : 18 ≤ m := by omega
      have h0 := ih m (by omega) hm
      have h1 : 6*(a m:ℝ) ≤ a (m+4) := by exact_mod_cast four_round_propagation m
      have h2 : Real.sqrt ((2:ℝ)^(m+4)) = Real.sqrt ((2:ℝ)^m)*4 := by
        rw [pow_add, Real.sqrt_mul (by positivity)]; norm_num
      rw [he]; dsimp [G] at h0 ⊢
      rw [h2, Nat.cast_add]; norm_num only [Nat.cast_ofNat]
      have hm' : (8:ℝ) ≤ m := by exact_mod_cast (show 8 ≤ m by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr hm') (Real.sqrt_nonneg ((2:ℝ)^m))]

private theorem finite_pos {n : ℕ} (hn : n < 18) (h1 : n ≠ 1) (h3 : n ≠ 3) : 0 < b n := by
  interval_cases n <;> first | contradiction | exact finite_positive_0 | exact finite_positive_2 | exact finite_positive_4 | exact finite_positive_5 | exact finite_positive_6 | exact finite_positive_7 | exact finite_positive_8 | exact finite_positive_9 | exact finite_positive_10 | exact finite_positive_11 | exact finite_positive_12 | exact finite_positive_13 | exact finite_positive_14 | exact finite_positive_15 | exact finite_positive_16 | exact finite_positive_17

private theorem cutoff_lt_of_positive {n : ℕ} (h : 0 < b n) : cutoff n < a n := by
  unfold b at h
  rw [capacity_succ, Nat.cast_add] at h
  omega

private theorem endpoint_growth (n : ℕ) (hn : 4 ≤ n) :
    (spare n (a n):ℝ) ≤ G n ∧ 0 < b n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hh : n < 4
    · have he : n+1=4 := by omega
      rw [he]
      have hb := wins_size_le (spare_spec (le_refl (a 4)))
      have hb' : (spare 4 (a 4):ℝ) ≤ 16 := by exact_mod_cast (show spare 4 (a 4) ≤ 16 by omega)
      exact ⟨by norm_num [G]; linarith, finite_positive_4⟩
    · obtain ⟨hR,hB⟩ := ih (by omega)
      have hstep := endpoint_step n (cutoff_lt_of_positive hB)
      have hs : Real.sqrt ((2:ℝ)^(n+1)) = Real.sqrt ((2:ℝ)^n)*Real.sqrt 2 := by
        rw [pow_succ, Real.sqrt_mul (by positivity)]
      have root : (4:ℝ)/3 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
      have Hend : (spare (n+1) (a (n+1)):ℝ) ≤ G (n+1) := by
        dsimp [G] at hR ⊢
        rw [hs,Nat.cast_succ]
        have H := mul_le_mul_of_nonneg_left root (show 0 ≤ 3*((n:ℝ)+1)*Real.sqrt ((2:ℝ)^n) by positivity)
        nlinarith [Real.sqrt_nonneg ((2:ℝ)^n)]
      refine ⟨Hend, ?_⟩
      by_cases hn' : n+1 < 18
      · exact finite_pos hn' (by omega) (by omega)
      have H : spare (n+1) (a (n+1)) < a (n+1) := by exact_mod_cast (lt_of_le_of_lt Hend (growth _ (by omega)))
      have hc := le_a_of_initial (wins_weaken (cutoff_wins (n+1)) le_rfl (show cutoff (n+1)+0 ≤ cutoff (n+1)+a (n+1) by omega))
      have hne : b (n+1) ≠ 0 := fun e => (Nat.not_le_of_lt H) (le_spare ((b_zero_iff_diagonal _).mp e))
      unfold b at *
      rw [capacity_succ (n+1), Nat.cast_add] at hne ⊢
      omega

theorem strict_except (n : ℕ) (h1 : n ≠ 1) (h3 : n ≠ 3) : 0 < b n := by
  by_cases hn : 4 ≤ n
  · exact (endpoint_growth n hn).2
  · exact finite_pos (by omega) h1 h3
end A010033Game
namespace A010033Game
open OMA.S_oeis_a010033
theorem zero_at_1 : b 1 = 0 := by
  apply (b_zero_iff_diagonal _).2
  have hw : Wins 1 1 1 := ⟨0,by decide,1,by decide,(wins_of_small 0 (by decide)),(wins_of_small 0 (by decide))⟩
  have H := budget_valid (initial_wins_of_max 1) 1
  change 2*a 1+0 ≤ 3 at H
  apply wins_weaken hw <;> omega
theorem zero_at_3 : b 3 = 0 := by
  apply (b_zero_iff_diagonal _).2
  have hw : Wins 3 3 3 := ⟨1,by decide,3,by decide,⟨0,by decide,2,by decide,⟨0,by decide,1,by decide,(wins_of_small 0 (by decide)),(wins_of_small 0 (by decide))⟩,⟨0,by decide,1,by decide,(wins_of_small 0 (by decide)),(wins_of_small 0 (by decide))⟩⟩,⟨1,by decide,1,by decide,⟨0,by decide,1,by decide,(wins_of_small 0 (by decide)),(wins_of_small 0 (by decide))⟩,⟨0,by decide,1,by decide,(wins_of_small 0 (by decide)),(wins_of_small 0 (by decide))⟩⟩⟩
  have H := budget_valid (initial_wins_of_max 2) 1
  change 2*a 2+0 ≤ 5 at H
  have K := finite_positive_2
  change 0 < 2*(a 2:ℤ) - (a 3:ℤ) at K
  apply wins_weaken hw <;> omega
theorem strictness_complete : (∀ n : ℕ, n ≠ 1 → n ≠ 3 → 0 < b n) ∧ b 1 = 0 ∧ b 3 = 0 :=
  ⟨strict_except,zero_at_1,zero_at_3⟩
end A010033Game

namespace A010033Game
open OMA.S_oeis_a010033
open Filter Asymptotics

/-- Number of transcripts with fewer than k vulnerable answers. -/
def bad : ℕ → ℕ → ℕ
  | _,0 => 0
  | 0,_+1 => 1
  | n+1,k+1 => bad n k + bad n (k+1)

/-- Each removed fresh candidate can supply k+1 spent candidates, apart
from a bounded population of low-weight truthful transcripts. -/
theorem exchange {q u v : ℕ} (hw : Wins q u v) (k d : ℕ) (hd : d ≤ u - bad q k) :
    Wins q (u-d) (v+(k+1)*d) := by
  induction q generalizing k d u v with
  | zero =>
    change u+v ≤ 1 at hw
    cases k with
    | zero => change u-d + (v+1*d) ≤ 1; simp; omega
    | succ k =>
      change d ≤ u-1 at hd
      have : d=0 := by omega
      subst d; simpa [Wins] using hw
  | succ q ih =>
    cases k with
    | zero =>
      simp only [zero_add,one_mul]
      apply wins_weaken hw <;> simp [bad] at hd <;> omega
    | succ k =>
      obtain ⟨x,hx,y,hy,hyb,hnb⟩ := hw
      let e := min d (x - bad q k)
      let f := d-e
      have he : e ≤ x - bad q k := min_le_right _ _
      have hf : f ≤ (u-x)-bad q (k+1) := by
        change d ≤ u - (bad q k + bad q (k+1)) at hd
        dsimp [e,f]; omega
      have hef : d=e+f := by dsimp [e,f]; omega
      have sum : (k+1+1)*d = (k+1)*e+e+(k+1+1)*f := by
        conv_lhs => rw [hef,Nat.mul_add]
        rw [Nat.add_mul (k+1) 1 e,one_mul]
      have Y := ih hyb k e he
      have N := ih hnb (k+1) f hf
      refine ⟨x-e,by omega,y+(k+1)*e,by omega,Y,?_⟩
      convert N using 1 <;> omega

theorem bad_bound (q k : ℕ) : (bad q k:ℝ) ≤ (3:ℝ)^k*(4/3:ℝ)^q := by
  induction q generalizing k with
  | zero =>
    cases k with
    | zero => norm_num [bad]
    | succ k =>
      simp only [bad,Nat.cast_one,pow_zero,mul_one]
      exact one_le_pow₀ (by norm_num)
  | succ q ih =>
    cases k with
    | zero => simp [bad]; positivity
    | succ k =>
      simp only [bad,Nat.cast_add]
      have H := add_le_add (ih k) (ih (k+1))
      rw [pow_succ (3:ℝ) k] at H ⊢
      rw [pow_succ (4/3:ℝ) q]
      linarith

theorem exp_lower (q : ℕ) : (3/2:ℝ)^q ≤ 4*(a q:ℝ) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases h : q<4
    · have H : 1 ≤ a q := le_a_of_initial (wins_of_small q (by decide))
      have H' : (1:ℝ) ≤ a q := by exact_mod_cast H
      have Q : (3/2:ℝ)^q ≤ 4 := by interval_cases q <;> norm_num
      linarith
    · let m := q-4
      have he : q=m+4 := by dsimp [m]; omega
      have H := ih m (by omega)
      have K : 6*(a m:ℝ) ≤ a (m+4) := by exact_mod_cast four_round_propagation m
      rw [he,pow_add]
      norm_num
      linarith [Nat.cast_nonneg (α:=ℝ) (a m)]

end A010033Game
namespace A010033Game
open OMA.S_oeis_a010033
open Filter Asymptotics

theorem eventually_capacity (t : ℕ) : ∀ᶠ q in atTop, t ≤ a q := by
  have hp := tendsto_pow_atTop_atTop_of_one_lt (show 1 < (3/2:ℝ) by norm_num)
  filter_upwards [tendsto_atTop.1 hp (4*(t:ℝ))] with q hq
  change 4*(t:ℝ) ≤ (3/2:ℝ)^q at hq
  exact_mod_cast (show (t:ℝ) ≤ (a q:ℝ) by linarith [exp_lower q])

theorem eventually_bad (k : ℕ) : ∀ᶠ q in atTop, 2 * bad q k ≤ a q := by
  have hp := tendsto_pow_atTop_atTop_of_one_lt (show 1 < (9/8:ℝ) by norm_num)
  filter_upwards [tendsto_atTop.1 hp (8*(3:ℝ)^k)] with q hq
  change 8*(3:ℝ)^k ≤ (9/8:ℝ)^q at hq
  have h := mul_le_mul_of_nonneg_right hq (show 0 ≤ (4/3:ℝ)^q by positivity)
  rw [←mul_pow, show (9/8:ℝ)*(4/3) = 3/2 by norm_num] at h
  exact_mod_cast (show (2:ℝ)*(bad q k:ℝ) ≤ (a q:ℝ) by linarith [bad_bound q k,exp_lower q])

theorem defect_estimate {q k : ℕ} (hk : 2 ≤ k) (h6 : 6 ≤ a q)
    (ha : k+1 ≤ a q) (hbad : 2*bad q k ≤ a q) :
    (↑(k+1:ℕ):ℝ)*(b q:ℝ) ≤ 2*(a q:ℝ) := by
  let t := a q/(k+1)
  have hsum : a q%(k+1)+(k+1)*t=a q := Nat.mod_add_div _ _
  have hr := Nat.mod_lt (a q) (show 0 < k+1 by omega)
  have ht : 3*t ≤ (k+1)*t := Nat.mul_le_mul_right _ (by omega)
  have hfit : t+1 ≤ a q - bad q k := by omega
  have hw := exchange (initial_wins_of_max q) k (t+1) hfit
  have md : (k+1)*(t+1) = (k+1)*t+(k+1) := by rw [Nat.mul_succ]
  have hc : a q-(t+1) ≤ cutoff q := by
    apply le_csSup (show BddAbove {u : ℕ | Wins q u (a q)} from ⟨2^q, fun u hu => by have H := wins_size_le (show Wins q u (a q) from hu); omega⟩)
    apply wins_weaken hw le_rfl
    omega
  have hca : cutoff q ≤ a q := le_a_of_initial
    (wins_weaken (cutoff_wins q) le_rfl (by omega))
  have hb : a q-cutoff q ≤ t+1 := by omega
  have hmul := Nat.mul_le_mul_left (k+1) hb
  have hfinal : (k+1)*(a q-cutoff q) ≤ 2*a q := by omega
  have hid : b q = ((a q-cutoff q:ℕ):ℤ) := by
    unfold b; rw [capacity_succ, Nat.cast_add]; omega
  rw [hid]
  exact_mod_cast hfinal

/-- The first little-o clause follows using only strategies for the stated game. -/
theorem first_limit :
    (fun q => (b q:ℝ)) =o[atTop] (fun q => (a q:ℝ)) := by
  apply Asymptotics.isLittleO_iff.2
  intro c hc
  obtain ⟨m,hm⟩ := exists_nat_gt (2/c)
  let k := m+2
  have hK : 2 ≤ c*(↑(k+1:ℕ):ℝ) := by
    have H := (div_lt_iff₀ hc).mp hm
    have HH : (m:ℝ) ≤ (↑(k+1:ℕ):ℝ) := by exact_mod_cast (show m ≤ k+1 by dsimp [k]; omega)
    linarith [mul_le_mul_of_nonneg_left HH (le_of_lt hc)]
  filter_upwards [eventually_bad k,eventually_capacity 6,eventually_capacity (k+1)] with q hbad h6 ha
  have bound := defect_estimate (show 2 ≤ k by dsimp [k]; omega) h6 ha hbad
  have hca : cutoff q ≤ a q := le_a_of_initial
    (wins_weaken (cutoff_wins q) le_rfl (by omega))
  have hb : 0 ≤ b q := by unfold b; rw [capacity_succ,Nat.cast_add]; omega
  change ‖(b q:ℝ)‖ ≤ c*‖(a q:ℝ)‖
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (show (0:ℝ) ≤ b q by exact_mod_cast hb),
    abs_of_nonneg (Nat.cast_nonneg _)]
  by_contra! H
  have hh := mul_lt_mul_of_pos_left H (show (0:ℝ)<(↑(k+1:ℕ):ℝ) by positivity)
  nlinarith only [bound,hh,mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (α:=ℝ) (a q))]
end A010033Game
namespace A010033Game
open OMA.S_oeis_a010033 Filter Asymptotics

theorem all_except_second_limit :
    (fun n => (b n : ℝ)) =o[atTop] (fun n => (a n : ℝ)) ∧
    (∀ n : ℕ, n ≠ 1 → n ≠ 3 → 0 < b n) ∧ b 1 = 0 ∧ b 3 = 0 :=
  ⟨first_limit,strictness_complete⟩
end A010033Game

namespace A010033Game
open OMA.S_oeis_a010033

/-- A supporting line on the last three deficit lengths of the frontier. -/
def LocalLine (q : ℕ) (s E : ℝ) : Prop :=
  ∀ d : ℕ, d ≤ a q ∧ (d:ℤ) ≤ 3*b q →
    (spare q (a q-d):ℝ) ≤ (a q:ℝ)+E+s*((d:ℝ)-(b q:ℝ))

private theorem cut_le (q : ℕ) : cutoff q ≤ a q :=
  le_a_of_initial (wins_weaken (cutoff_wins q) le_rfl (by omega))

private theorem defect_id (q : ℕ) : b q = (a q:ℤ)-cutoff q := by
  rw [b,capacity_succ,Nat.cast_add]; ring

/-- An upper supporting line at a single budget bounds the positive part of the
second difference. No bound on the optimum split is assumed. -/
theorem second_upper_of_line (q : ℕ) {s E : ℝ} (hs : 0 ≤ s) (hE : 0 ≤ E)
    (line : LocalLine q s E) (small : 4*(b q:ℝ)+2*E < a q) :
    (a q:ℝ)*(c q:ℝ) ≤ 4*(b q:ℝ)^2+3*E*(b q:ℝ) := by
  have hB : 0 ≤ b q := by rw [defect_id]; have := cut_le q; omega
  have B0 : (0:ℝ) ≤ b q := by exact_mod_cast hB
  have cId : (c q:ℝ) = 2*(b q:ℝ)-(b (q+1):ℝ) := by simp [c]
  by_cases pos : 0 < c q
  · obtain ⟨i,hi,v,hv,hw,hn⟩ := cutoff_wins (q+1)
    let j := cutoff (q+1)-i
    let x := a q-i
    let y := a q-j
    have hiA := le_a_of_initial (wins_weaken hw le_rfl (show i+0 ≤ i+v by omega))
    have hjA : j ≤ a q := le_a_of_initial (wins_weaken hn le_rfl (by dsimp [j]; omega))
    have XY : (x:ℤ)+(y:ℤ) = b q+b (q+1) := by
      rw [defect_id q,defect_id (q+1),capacity_succ q,Nat.cast_add]
      dsimp [x,y,j] at *; omega
    have X : (x:ℤ) ≤ 3*b q := by unfold c at pos; omega
    have Y : (y:ℤ) ≤ 3*b q := by unfold c at pos; omega
    have Hx := line x ⟨Nat.sub_le _ _,X⟩
    have Hy := line y ⟨Nat.sub_le _ _,Y⟩
    rw [show a q-x=i by dsimp [x]; omega] at Hx
    rw [show a q-y=j by dsimp [y]; omega] at Hy
    have hno : a (q+1)-v+i ≤ spare q j := le_spare hn
    have hyes := le_spare hw
    have R : (a (q+1):ℝ)+i ≤ spare q i + (spare q j:ℝ) := by exact_mod_cast
      (show a (q+1)+i ≤ spare q i+spare q j by omega)
    have A1 : (a (q+1):ℝ) = 2*(a q:ℝ)-(b q:ℝ) := by
      simp only [b,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]; ring
    have IX : (i:ℝ)+x=a q := by exact_mod_cast (show i+x=a q by dsimp [x]; omega)
    have XR : (x:ℝ) ≤ 3*(b q:ℝ) := by exact_mod_cast X
    have XYr : (x:ℝ)+y=(b q:ℝ)+(b (q+1):ℝ) := by exact_mod_cast XY
    have H : (a q:ℝ)-4*(b q:ℝ)-2*E ≤ s*((b (q+1):ℝ)-(b q:ℝ)) := by linarith [congrArg (s*·) XYr]
    have delta : (b q:ℝ) ≤ b (q+1) := by
      by_contra! h
      linarith [mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr h.le)]
    have H0 := line 0 ⟨Nat.zero_le _,by omega⟩
    simp only [Nat.cast_zero,zero_sub,Nat.sub_zero,mul_neg] at H0
    have slope : s*(b q:ℝ) ≤ (a q:ℝ)+E := by linarith [Nat.cast_nonneg (α:=ℝ) (spare q (a q))]
    have PC : (0:ℝ) < c q := by exact_mod_cast pos
    have hh := mul_le_mul_of_nonneg_right slope (sub_nonneg.mpr delta)
    have h1 := mul_le_mul_of_nonneg_right H B0
    nlinarith only [hh,h1,mul_nonneg hE PC.le,cId,congrArg (E*·) cId,congrArg ((a q:ℝ)*·) cId]
  · have nn : (c q:ℝ) ≤ 0 := by exact_mod_cast (le_of_not_gt pos)
    exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) nn).trans (by positivity)
end A010033Game
namespace A010033Game
open OMA.S_oeis_a010033
private theorem linear_capacity (q : ℕ) : q/4+1 ≤ a q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases h : q<4
    · have one : 1 ≤ a q := le_a_of_initial (wins_of_small q (by decide))
      omega
    · let m:=q-4
      have he : q=m+4 := by dsimp [m]; omega
      have H := ih m (by omega)
      have G := four_round_propagation m
      rw [he]; omega

theorem scaled_defect (q : ℕ) (hq : 64 ≤ q) :
    (q:ℝ)*(b q:ℝ) ≤ 64*(a q:ℝ) := by
  let k := q/32
  have K : 2 ≤ k := by dsimp [k]; omega
  have X : 16*k+18 ≤ q := by dsimp [k]; omega
  have C := linear_capacity q
  have kA : k+1 ≤ a q := by dsimp [k]; omega
  have step : (3:ℝ)^k ≤ ((9/8:ℝ)^16)^k := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hh := mul_le_mul (show (8:ℝ) ≤ (9/8:ℝ)^18 by norm_num) step (by positivity) (by positivity)
  rw [←pow_mul,←pow_add] at hh
  have H : 8*(3:ℝ)^k ≤ (9/8:ℝ)^q := hh.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have h := mul_le_mul_of_nonneg_right H (show 0 ≤ (4/3:ℝ)^q by positivity)
  rw [←mul_pow,show (9/8:ℝ)*(4/3) = 3/2 by norm_num] at h
  have HB : 2*bad q k ≤ a q := by
    exact_mod_cast (show (2:ℝ)*(bad q k:ℝ) ≤ (a q:ℝ) by linarith [bad_bound q k, exp_lower q])
  have est := defect_estimate K (by omega) kA HB
  have B : 0 ≤ b q := by rw [defect_id]; have := cut_le q; omega
  have scale : (q:ℝ) ≤ 32*(↑(k+1:ℕ):ℝ) := by exact_mod_cast (show q ≤ 32*(k+1) by dsimp [k]; omega)
  linarith [mul_le_mul_of_nonneg_right scale (show (0:ℝ) ≤ b q by exact_mod_cast B)]

end A010033Game


namespace A010033Game
open OMA.S_oeis_a010033

private def Bet (x a b : ℕ) : Prop := min a b ≤ x ∧ x ≤ max a b

private theorem anti_spare {q i j : ℕ} (h : i ≤ j) (hd : j ≤ a q) :
    spare q j ≤ spare q i := by
  have := spare_total_mono hd h
  omega

noncomputable def score (q : ℕ) (s : ℝ) (u : ℕ) := (spare q u:ℝ)+s*(u:ℝ)

def MixBound (q D T : ℕ) : Prop :=
  ∀ (s : ℝ) (lo hi u : ℕ), lo ≤ a q → hi ≤ a q → a q ≤ lo+D → a q ≤ hi+D →
    min lo hi ≤ u → u ≤ max lo hi →
    min (score q s lo) (score q s hi) ≤ score q s u + max s 0 * T

private theorem basic_score {q lo hi u : ℕ} {s : ℝ}
    (hl : lo ≤ a q) (hh : hi ≤ a q) (hb : Bet u lo hi) :
    min (score q s lo) (score q s hi) ≤ (spare q u:ℝ) + s*(max lo hi:ℕ) := by
  have hm : max lo hi ≤ a q := max_le hl hh
  have ha : (spare q (max lo hi):ℝ) ≤ spare q u := by exact_mod_cast anti_spare hb.2 hm
  have hMin : min (score q s lo) (score q s hi) ≤ score q s (max lo hi) := by
    rcases le_total lo hi with H|H
    · rw [max_eq_right H]; exact min_le_right _ _
    · rw [max_eq_left H]; exact min_le_left _ _
  unfold score at hMin ⊢
  linarith

theorem mix_trivial (q D : ℕ) : MixBound q D (a q) := by
  intro s lo hi u hl hh _ _ h1 h2
  have h := basic_score (s:=s) hl hh ⟨h1,h2⟩
  have hm : ((max lo hi:ℕ):ℝ) ≤ a q := by exact_mod_cast max_le hl hh
  have hu : (u:ℝ) ≤ (max lo hi:ℕ) := by exact_mod_cast h2
  unfold score at h ⊢
  by_cases hS : 0 ≤ s
  · rw [max_eq_left hS]
    linarith [mul_le_mul_of_nonneg_left hm hS,mul_nonneg hS (Nat.cast_nonneg (α:=ℝ) u)]
  · rw [max_eq_right (le_of_not_ge hS),zero_mul,add_zero]
    linarith [mul_le_mul_of_nonpos_left hu (le_of_not_ge hS)]

private theorem splice_rectangle (L R : ℕ → ℝ) (E : ℝ)
    {i0 i1 j0 j1 z : ℕ} {C : ℝ}
    (start : C ≤ L i0+R j0) (finish : C ≤ L i1+R j1)
    (hz : Bet z (i0+j0) (i1+j1))
    (LI : ∀ i, Bet i i0 i1 → min (L i0) (L i1) ≤ L i+E)
    (RJ : ∀ j, Bet j j0 j1 → min (R j0) (R j1) ≤ R j+E) :
    ∃ i j, Bet i i0 i1 ∧ Bet j j0 j1 ∧ i+j=z ∧ C ≤ L i+R j+E := by
  have left (j : ℕ) (hj : Bet j j0 j1) (a0 : C ≤ L i0+R j) (a1 : C ≤ L i1+R j)
      (hz' : Bet z (i0+j) (i1+j)) : ∃ i j, Bet i i0 i1 ∧ Bet j j0 j1 ∧ i+j=z ∧ C ≤ L i+R j+E := by
    have hi : Bet (z-j) i0 i1 := by unfold Bet at *; omega
    have he : z-j+j=z := by unfold Bet at *; omega
    have H : C-R j ≤ min (L i0) (L i1) := le_min (by linarith) (by linarith)
    exact ⟨_,j,hi,hj,he,by linarith [LI (z-j) hi]⟩
  have right (i : ℕ) (hi : Bet i i0 i1) (a0 : C ≤ L i+R j0) (a1 : C ≤ L i+R j1)
      (hz' : Bet z (i+j0) (i+j1)) : ∃ i j, Bet i i0 i1 ∧ Bet j j0 j1 ∧ i+j=z ∧ C ≤ L i+R j+E := by
    have hj : Bet (z-i) j0 j1 := by unfold Bet at *; omega
    have he : i+(z-i)=z := by unfold Bet at *; omega
    have H : C-L i ≤ min (R j0) (R j1) := le_min (by linarith) (by linarith)
    exact ⟨i,_,hi,hj,he,by linarith [RJ (z-i) hj]⟩
  by_cases m : C ≤ L i1+R j0
  · by_cases h : Bet z (i0+j0) (i1+j0)
    · exact left j0 (by unfold Bet; omega) start m h
    · exact right i1 (by unfold Bet; omega) m finish (by unfold Bet at *; omega)
  · have M : C ≤ L i0+R j1 := by linarith
    by_cases h : Bet z (i0+j0) (i0+j1)
    · exact right i0 (by unfold Bet; omega) start M h
    · exact left j1 (by unfold Bet; omega) M finish (by unfold Bet at *; omega)

private theorem repair {q i j D : ℕ} (hi : i ≤ a q) (hj : j ≤ a q)
    (shortage : i ≤ spare q j+D) (k : ℕ) :
    ∃ j' ≤ j, i ≤ spare q j' ∧ j ≤ j'+(bad q k + D/(k+1)+1) := by
  let t := D/(k+1)+1
  by_cases h : bad q k+t ≤ j
  · have hw := exchange (spare_spec hj) k t (by omega)
    have hr := Nat.mod_lt D (show 0<k+1 by omega)
    have hd := Nat.mod_add_div D (k+1)
    have hmul : (k+1)*t=(k+1)*(D/(k+1))+(k+1) := Nat.mul_succ _ _
    have hh := le_spare hw
    exact ⟨j-t,Nat.sub_le _ _,by omega,by dsimp [t]; omega⟩
  · have h0 : Wins q 0 i := wins_weaken (initial_wins_of_max q) (Nat.zero_le _) (by omega)
    exact ⟨0,Nat.zero_le _,le_spare h0,by dsimp [t] at h; omega⟩

end A010033Game
namespace A010033Game
open OMA.S_oeis_a010033

theorem mix_step {q D D' T : ℕ} (hD : 2*a q+D ≤ a (q+1)+D')
    (ih : MixBound q D' T) (k : ℕ) :
    MixBound (q+1) D (T+(bad q k+D'/(k+1)+1)) := by
  intro s lo hi u hl hh nd0 nd1 hu0 hu1
  let H := bad q k+D'/(k+1)+1
  let C := min (score (q+1) s lo) (score (q+1) s hi)
  change C ≤ score (q+1) s u+max s 0*(↑(T+H:ℕ):ℝ)
  have hs0 : C ≤ (spare (q+1) u:ℝ)+s*(max lo hi:ℕ) :=
    basic_score hl hh ⟨hu0,hu1⟩
  by_cases hs : 0 ≤ s
  · rw [max_eq_left hs,Nat.cast_add]
    by_cases near : max lo hi ≤ u+H
    · have HM : ((max lo hi:ℕ):ℝ) ≤ (u:ℝ)+H := by exact_mod_cast near
      change C ≤ (spare (q+1) u:ℝ)+s*u+s*((T:ℝ)+H)
      linarith [mul_le_mul_of_nonneg_left HM hs,mul_nonneg hs (Nat.cast_nonneg (α:=ℝ) T)]
    obtain ⟨i0,j0,h0,hi0,hj0,hf0,hw0⟩ := spare_split_attained hl
    obtain ⟨i1,j1,h1,hi1,hj1,hf1,hw1⟩ := spare_split_attained hh
    have sc {i j w : ℕ} (he : i+j=w) (hf : i ≤ spare q j)
        (hw : spare (q+1) w=spare q i+spare q j-i) :
        score (q+1) s w = score q (s-1) i + score q s j := by
      have hW : (spare (q+1) w:ℝ)+i=spare q i+(spare q j:ℝ) := by exact_mod_cast
        (show spare (q+1) w+i=spare q i+spare q j by omega)
      have ew : (w:ℝ)=i+(j:ℝ) := by exact_mod_cast he.symm
      unfold score
      linarith [congrArg (s*·) ew]
    have SL : C ≤ score q (s-1) i0+score q s j0 := (min_le_left _ _).trans_eq (sc h0 hf0 hw0)
    have SR : C ≤ score q (s-1) i1+score q s j1 := (min_le_right _ _).trans_eq (sc h1 hf1 hw1)
    have M : max (s-1) 0 ≤ s := max_le (by linarith) hs
    obtain ⟨i,j,hbi,hbj,hz,profit⟩ := splice_rectangle (score q (s-1)) (score q s) (s*T) SL SR
      (show Bet (u+H) (i0+j0) (i1+j1) by unfold Bet; rw [h0,h1]; exact ⟨hu0.trans (Nat.le_add_right u H), le_of_lt (lt_of_not_ge near)⟩)
      (fun z hz => (ih (s-1) i0 i1 z hi0 hi1 (by omega) (by omega) hz.1 hz.2).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right M (Nat.cast_nonneg _))))
      (fun z hz => by simpa only [max_eq_left hs] using ih s j0 j1 z hj0 hj1 (by omega) (by omega) hz.1 hz.2)
    have hiA : i ≤ a q := hbi.2.trans (max_le hi0 hi1)
    have hjA : j ≤ a q := hbj.2.trans (max_le hj0 hj1)
    have shortage : i ≤ spare q j+D' := by
      have ha := anti_spare hbj.2 (max_le hj0 hj1)
      rcases le_total j0 j1 with h|h
      · rw [max_eq_right h] at ha; omega
      · rw [max_eq_left h] at ha; omega
    obtain ⟨j',hj',fit,loss⟩ := repair hiA hjA shortage k
    change j ≤ j'+H at loss
    have hj'A := hj'.trans hjA
    have win := witness_split (spare_spec hiA) (spare_spec hj'A) fit
    have total := le_a_of_initial (wins_weaken win le_rfl (by omega))
    have mono := anti_spare (show u ≤ i+j' by omega) total
    have S := spare_split_lower hiA hj'A fit
    have V := anti_spare hj' hjA
    have hW : (spare q i:ℝ)+spare q j ≤ spare (q+1) u+(i:ℝ) := by exact_mod_cast
      (show spare q i+spare q j ≤ spare (q+1) u+i by omega)
    have ez : (i:ℝ)+j=(u:ℝ)+H := by exact_mod_cast hz
    unfold score at profit
    change C ≤ (spare (q+1) u:ℝ)+s*u+s*((T:ℝ)+H)
    linarith [congrArg (s*·) ez]
  · rw [max_eq_right (le_of_not_ge hs),zero_mul,add_zero]
    change C ≤ (spare (q+1) u:ℝ)+s*u
    linarith [mul_le_mul_of_nonpos_left (show (u:ℝ) ≤ (max lo hi:ℕ) by exact_mod_cast hu1) (le_of_not_ge hs)]

end A010033Game


namespace A010033Game
open OMA.S_oeis_a010033

noncomputable def defect (q : ℕ) : ℕ := a q-cutoff q
theorem cutoff_le_capacity (q : ℕ) : cutoff q  ≤  a q :=
  le_a_of_initial (wins_weaken (cutoff_wins q) le_rfl (by omega))
theorem defect_cast (q : ℕ) : (defect q:ℤ)=b q := by
  rw [defect,Nat.cast_sub (cutoff_le_capacity q),b,capacity_succ,Nat.cast_add]; ring
theorem defect_sum (q : ℕ) : a (q+1)+defect q=2*a q := by
  unfold defect; rw [capacity_succ]; have := cutoff_le_capacity q; omega
theorem before_cutoff {q d : ℕ} (h : d  <  defect q) : spare q (a q-d)  <  a q := by
  by_contra! hn
  have hw := wins_weaken (spare_spec (q:=q) (u:=a q-d) (Nat.sub_le _ _)) le_rfl
    (show a q-d+a q  ≤  a q-d+spare q (a q-d) by omega)
  have hle : a q-d  ≤  cutoff q := by
    apply le_csSup (show BddAbove {u : ℕ | Wins q u (a q)} from ⟨2^q,fun u hu => by
      have H := wins_size_le (show Wins q u (a q) from hu); omega⟩)
    exact hw
  unfold defect at h; omega

/-- A line through (M,A), chosen by the tightest point to its left. -/
private theorem supporting {F : ℕ  →  ℝ} {A : ℝ} {M Z U : ℕ}
    (hM : 0 < M) (hZ : M ≤ Z) (hFin : ∀ d ≤ Z, F d  <  A)
    (hpair : ∀ x < M, ∀ y, Z ≤ y  →  y ≤ U  →  ∀ s : ℝ, 0 ≤ s  → 
      min (F x-s*x) (F y-s*y)  ≤  F Z - s*M) (hzero : 0 ≤ F 0) :
    ∃ s : ℝ, 0 ≤ s  ∧  s*M ≤ A  ∧  ∀ d ≤ U, F d  ≤  A+s*((d:ℝ)-M) := by
  let price := fun x : ℕ => (A-F x)/((M:ℝ)-x)
  obtain ⟨x,hx,hm⟩ := Finset.exists_min_image (Finset.range M) price
    ⟨0,Finset.mem_range.mpr hM⟩
  have hxM := Finset.mem_range.mp hx
  have pos (y : ℕ) (hy : y < M) : (0:ℝ) < (M:ℝ)-y :=
    sub_pos.mpr (by exact_mod_cast hy)
  have sN : 0  ≤  price x := div_nonneg (sub_nonneg.mpr (le_of_lt (hFin x (by omega)))) (le_of_lt (pos x hxM))
  have eq : price x*((M:ℝ)-x)=A-F x := by
    exact div_mul_cancel₀ _ (ne_of_gt (pos x hxM))
  have below (d : ℕ) (hd : d < M) : F d  ≤  A+price x*((d:ℝ)-M) := by
    have HH := hm d (Finset.mem_range.mpr hd)
    have LL := (le_div_iff₀ (pos d hd)).mp HH
    linarith
  refine ⟨price x,sN,by have H := below 0 hM; simp only [Nat.cast_zero,zero_sub,mul_neg] at H; linarith,?_⟩
  intro d hd
  by_cases l : d < M
  · exact below d l
  by_cases l2 : d ≤ Z
  · have pos' : (0:ℝ) ≤ (d:ℝ)-M := by exact_mod_cast (sub_nonneg.mpr (show (M:ℝ)  ≤  (d:ℝ) by exact_mod_cast le_of_not_gt l))
    linarith [hFin d l2,mul_nonneg sN pos']
  have hh := hpair x hxM d (by omega) hd (price x) sN
  rcases min_le_iff.mp hh with h|h <;> linarith [hFin Z le_rfl]

theorem line_from_mix {q T : ℕ} (mix : MixBound q (3*defect q) T)
    (hbig : T+1 < defect q) :
    ∃ s : ℝ, 0 ≤ s  ∧  s*(↑(defect q-(T+1):ℕ):ℝ)  ≤  a q  ∧ 
      LocalLine q s (s*(↑(T+1:ℕ):ℝ)) := by
  let B := defect q
  let Z := B-1
  let M := B-(T+1)
  let U := min (3*B) (a q)
  let F := fun d : ℕ => (spare q (a q-d):ℝ)
  have Bcap : B  ≤  a q := Nat.sub_le _ _
  have hz : Z+1=B := by dsimp [Z,B]; omega
  have hm : M+T=Z := by dsimp [M,Z,B]; omega
  have up : U ≤ a q := min_le_right _ _
  have fu (d : ℕ) (hd : d ≤ Z) : F d  <  a q := by
    dsimp [F]
    exact_mod_cast before_cutoff (show d < defect q by dsimp [B] at hz; omega)
  have pair : ∀ x < M, ∀ y, Z ≤ y  →  y ≤ U  →  ∀ s : ℝ, 0 ≤ s  → 
      min (F x-s*x) (F y-s*y)  ≤  F Z-s*M := by
    intro x hx y hy yu s hs
    have HH := mix s (a q-x) (a q-y) (a q-Z) (Nat.sub_le _ _) (Nat.sub_le _ _)
      (by dsimp [B] at hz; omega) (by have := min_le_left (3*B) (a q); change y ≤ min (3*B) (a q) at yu; dsimp [B] at *; omega)
      (by omega) (by omega)
    have ex (v : ℕ) (hv : v ≤ a q) : score q s (a q-v) = F v-s*v+s*(a q) := by
      unfold score; dsimp [F]; rw [Nat.cast_sub hv]; ring
    rw [ex x (by omega),ex y (by omega),ex Z (by omega),max_eq_left hs,
      min_add_add_right] at HH
    have hzm : (Z:ℝ)=M+(T:ℝ) := by exact_mod_cast hm.symm
    linarith [congrArg (s*·) hzm]
  obtain ⟨s,hs,sm,hmj⟩ := supporting (M:=M) (Z:=Z) (U:=U)
    (by dsimp [M,B]; omega) (by omega) fu pair (Nat.cast_nonneg _)
  refine ⟨s,hs,sm,?_⟩
  intro d ⟨hd,hdb⟩
  have castB : (B:ℤ)=b q := defect_cast q
  have val := hmj d (le_min (by omega) hd)
  have eqM : (M:ℝ)+(↑(T+1:ℕ):ℝ)=(b q:ℝ) := by exact_mod_cast (show (M:ℤ)+(↑(T+1:ℕ):ℤ)=b q by omega)
  change F d  ≤  _
  linarith [congrArg (s*·) eqM]
end A010033Game

namespace A010033Game
open OMA.S_oeis_a010033

theorem second_bound {q T : ℕ} (mix : MixBound q (3 * defect q) T)
    (small : 16 * defect q < a q) :
    (a q : ℝ) * (c q : ℝ) ≤ 4 * (b q : ℝ)^2 + 12 * (a q : ℝ) * (↑(T+1:ℕ):ℝ) := by
  have castB (n : ℕ) : (defect n : ℝ) = (b n : ℝ) := by exact_mod_cast defect_cast n
  have nonneg (n : ℕ) : (0:ℝ) ≤ b n := (Nat.cast_nonneg (defect n)).trans_eq (castB n)
  have cap : (0:ℝ) ≤ a q := Nat.cast_nonneg _
  have tpos : (0:ℝ) ≤ (↑(T+1:ℕ):ℝ) := Nat.cast_nonneg _
  have C : (c q : ℝ) = 2 * (b q : ℝ) - (b (q+1):ℝ) := by simp [c]
  have smallR : 16 * (b q:ℝ) < a q := by rw [←castB]; exact_mod_cast small
  by_cases short : defect q ≤ 6 * (T+1)
  · have sh : (b q:ℝ) ≤ 6 * (↑(T+1:ℕ):ℝ) := by rw [←castB]; exact_mod_cast short
    have csmall : (c q:ℝ) ≤ 12 * (↑(T+1:ℕ):ℝ) := by linarith [nonneg (q+1)]
    nlinarith only [mul_le_mul_of_nonneg_left csmall cap, sq_nonneg (b q:ℝ)]
  · have ht : T+1 < defect q := by omega
    obtain ⟨s,hs,sm,line⟩ := line_from_mix mix ht
    rw [Nat.cast_sub ht.le,castB] at sm
    have ratio : 6 * (↑(T+1:ℕ):ℝ) ≤ b q := by rw [←castB]; exact_mod_cast le_of_lt (lt_of_not_ge short)
    have weighted := mul_le_mul_of_nonneg_left ratio hs
    have w : s * (↑(T+1:ℕ):ℝ) ≤ (a q:ℝ)/5 := by linarith
    have coeff : s * (b q:ℝ) ≤ 2 * (a q:ℝ) := by linarith
    have active : 4 * (b q:ℝ) + 2 * (s * (↑(T+1:ℕ):ℝ)) < a q := by linarith
    have base := second_upper_of_line q hs (mul_nonneg hs tpos) line active
    nlinarith only [base,mul_le_mul_of_nonneg_right coeff tpos,mul_nonneg cap tpos]

end A010033Game

namespace A010033Game
open OMA.S_oeis_a010033

theorem scaled_defect_nat (q : ℕ) (h : 64 ≤ q) : q * defect q ≤ 64 * a q := by
  have H := scaled_defect q h
  have E : (defect q : ℝ) = (b q : ℝ) := by exact_mod_cast defect_cast q
  rw [← E] at H
  exact_mod_cast H

theorem growth_late {m : ℕ} (hm : 128 ≤ m) : 3 * a m ≤ 2 * a (m+1) := by
  have sc := scaled_defect_nat m (by omega)
  have hi := (Nat.mul_le_mul_right (defect m) hm).trans sc
  have eq := defect_sum m
  omega

theorem bad_mono_left (k : ℕ) : Monotone (fun m => bad m k) := by
  apply monotone_nat_of_le_succ
  intro m
  cases k with
  | zero => simp [bad]
  | succ k => simp only [bad]; omega

theorem mix_le {m D t t' : ℕ} (ih : MixBound m D t) (ht : t ≤ t') : MixBound m D t' := by
  intro s lo hi u hl hh dl dh h0 h1
  apply (ih s lo hi u hl hh dl dh h0 h1).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (show (t:ℝ) ≤ t' by exact_mod_cast ht) (le_max_right _ _))

/-- The slack of interpolating from a terminal horizon p to n. -/
noncomputable def horizonSlack (p n : ℕ) : ℕ :=
  a p + (n-p) * (bad n (p/32) + (320 * a n/p)/(p/32+1) + 1)

theorem mix_horizon {p n : ℕ} (hp : 128 ≤ p) (hpn : p ≤ n) :
    MixBound n (3 * defect n) (horizonSlack p n) := by
  let k := p/32
  let H := bad n k + (320 * a n/p)/(k+1)+1
  have interpolate (m : ℕ) (hm : p ≤ m) (hn : m ≤ n) (D : ℕ)
      (budget : p*D + 128*a m ≤ 320*a n) : MixBound m D (a p + (m-p)*H) := by
    induction m,hm using Nat.le_induction generalizing D with
    | base => simpa using mix_trivial p D
    | succ m hm ih =>
      have sc := scaled_defect_nat m (by omega)
      have incline := growth_late (m:=m) (by omega)
      have db := (Nat.mul_le_mul_right (defect m) hm).trans sc
      have next : p*(D+defect m)+128*a m ≤ 320*a n := by
        rw [Nat.mul_add]; omega
      have cost : D+defect m ≤ 320*a n/p := (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr
        (by rw [Nat.mul_comm]; omega)
      have step := mix_step (q:=m) (D:=D) (D':=D+defect m) (by have := defect_sum m; omega)
        (ih (by omega) _ next) k
      apply mix_le step
      have bc := bad_mono_left k (show m ≤ n by omega)
      have dc : (D+defect m)/(k+1) ≤ (320*a n/p)/(k+1) := Nat.div_le_div_right cost
      have len : m+1-p=m-p+1 := by omega
      rw [len,Nat.add_mul,one_mul]
      dsimp [H] at *
      omega
  apply interpolate n hpn le_rfl
  have scale := (Nat.mul_le_mul_right (defect n) hpn).trans (scaled_defect_nat n (by omega))
  rw [show p*(3*defect n)=3*(p*defect n) by ring]
  omega

theorem second_horizon {p n : ℕ} (hp : 128 ≤ p) (hpn : p ≤ n) (hn : 1024 < n) :
    (a n : ℝ) * (c n : ℝ) ≤ 4 * (b n : ℝ)^2 + 12 * (a n : ℝ) * (↑(horizonSlack p n+1:ℕ):ℝ) := by
  apply second_bound (mix_horizon hp hpn)
  have h := scaled_defect_nat n (by omega)
  have one : 1 ≤ a n := le_a_of_initial (wins_of_small n (by decide))
  by_cases z : defect n=0
  · omega
  have strict := Nat.mul_lt_mul_of_pos_right hn (Nat.pos_of_ne_zero z)
  omega
end A010033Game

namespace A010033Game
open OMA.S_oeis_a010033

/-- The largest spent population at any feasible fresh count satisfies this budget. -/
theorem spare_reserve {n u : ℕ} (hu : u ≤ a n) :
    2^n ≤ spare n u + (n+1)*u := by
  induction n generalizing u with
  | zero =>
    have w : Wins 0 u (1-u) := by
      have sz := wins_size_le (spare_spec hu)
      change u+(1-u) ≤ 1
      norm_num at sz; omega
    have z := le_spare w
    simpa using (show 1 ≤ spare 0 u + u by omega)
  | succ n ih =>
    obtain ⟨i,j,eq,hi,hj,ok,ws⟩ := spare_split_attained hu
    have h1 := ih hi
    have h2 := ih hj
    have mult : (n+1+1)*u=(n+1)*i+(n+1)*j+u := by rw [←eq]; ring
    rw [mult,pow_succ]
    omega

private def countLeaves (r : ℕ) (f : ℕ → ℕ) (j : ℕ) : ℕ :=
  match r with
  | 0 => f j
  | r+1 => countLeaves r f j + countLeaves r f (j+1)

/-- A first stage asks for the fixed truthful countLeaves, followed by any adaptive
suffix strategy. The integer j counts received no answers. -/
private theorem prefix_strategy {t : ℕ} {f : ℕ → ℕ}
    (ends : ∀ j, Wins t (f j) (j*f (j-1))) (r j : ℕ) :
    Wins (t+r) (countLeaves r f j) (j*countLeaves r f (j-1)) := by
  induction r generalizing j with
  | zero => exact ends j
  | succ r ih =>
    change Wins (t+r+1) (countLeaves r f j + countLeaves r f (j+1))
      (j*(countLeaves r f (j-1) + countLeaves r f (j-1+1)))
    have hj : j*countLeaves r f (j-1+1) = j*countLeaves r f j := by cases j <;> simp
    rw [Nat.mul_add,hj]
    refine ⟨countLeaves r f j,by omega,j*countLeaves r f (j-1),by omega,ih j,?_⟩
    simpa [Nat.add_mul] using (ih (j+1))

private theorem prefix_cut (r j h m : ℕ) :
    countLeaves r (fun z => if z ≤ h then m else 0) j = bad r (h+1-j)*m := by
  induction r generalizing j with
  | zero =>
    change (if j ≤ h then m else 0) = bad 0 (h+1-j)*m
    by_cases le : j ≤ h
    · rw [if_pos le,show h+1-j=(h-j)+1 by omega]; simp [bad]
    · rw [if_neg le,show h+1-j=0 by omega]; simp [bad]
  | succ r ih =>
    simp only [countLeaves,ih]
    by_cases le : j ≤ h
    · rw [show h+1-j=(h-j)+1 by omega,show h+1-(j+1)=h-j by omega]
      simp [bad,Nat.add_mul,Nat.add_comm]
    · rw [show h+1-j=0 by omega,show h+1-(j+1)=0 by omega]; simp [bad]

theorem prefix_capacity {q t h m : ℕ} (fresh : m ≤ a t) (budget : (t+h+2)*m ≤ 2^t) :
    bad q (h+1)*m ≤ a (t+q) := by
  let f := fun (j : ℕ) => if j ≤ h then m else 0
  have ends (j : ℕ) : Wins t (f j) (j*f (j-1)) := by
    have jf : f j ≤ m := by dsimp [f]; split <;> omega
    have jp : j*f (j-1) ≤ (h+1)*m := by
      dsimp [f]; split
      · rename_i e; exact Nat.mul_le_mul_right m (by omega)
      · simp
    have hd := spare_reserve (n:=t) (u:=f j) (jf.trans fresh)
    have wa := spare_spec (q:=t) (jf.trans fresh)
    have cap : (t+h+2)*m=(t+1)*m+(h+1)*m := by ring
    have sm := Nat.mul_le_mul_left (t+1) jf
    apply wins_weaken wa le_rfl
    omega
  have w := prefix_strategy ends q 0
  simp only [zero_mul] at w
  have hc := le_a_of_initial w
  dsimp [f] at hc
  simpa only [prefix_cut,Nat.sub_zero] using hc

/-- An upper bound using all but the low-weight truthful transcripts. -/
theorem tail_capacity (q k : ℕ) : (k+1)*(a q-bad q k) ≤ 2^q := by
  have w := exchange (initial_wins_of_max q) k (a q-bad q k) le_rfl
  have sz := wins_size_le w
  omega

end A010033Game

namespace A010033Game
open OMA.S_oeis_a010033

private def mass6 (r : ℕ) (x : ℤ) : ℤ :=
  2^r * (x^6 + 15*(r:ℤ)*x^4 + (45*(r:ℤ)^2-30*r)*x^2 +
    15*(r:ℤ)^3-30*(r:ℤ)^2+16*r)

private theorem mass6_step (r : ℕ) (x : ℤ) :
    mass6 (r+1) x = mass6 r (x-1)+mass6 r (x+1) := by
  unfold mass6
  push_cast
  rw [pow_succ]
  ring

private theorem bad_walk (r k j : ℕ) :
    bad (r+1) (k-j) = bad r (k-j)+bad r (k-(j+1)) := by
  by_cases h : j < k
  · rw [show k-j=(k-(j+1))+1 by omega,bad,Nat.add_comm]
  · rw [show k-j=0 by omega,show k-(j+1)=0 by omega]; simp [bad]

private theorem walk_tail (q k d : ℕ)
    (leaf : ∀ j < k, (d:ℤ)^6 ≤ (2*(j:ℤ)-q)^6) (r j : ℕ) :
    (bad r (k-j):ℤ)*(d:ℤ)^6 ≤ mass6 r (2*j+(r:ℤ)-q) := by
  induction r generalizing j with
  | zero =>
    by_cases hit : j < k
    · rw [show k-j=(k-(j+1))+1 by omega]
      simpa [bad,mass6] using leaf j hit
    · rw [show k-j=0 by omega]
      simpa [bad,mass6] using (show (0:ℤ) ≤ (2*(j:ℤ)-q)^6 by positivity)
  | succ r ih =>
    rw [bad_walk r k j,mass6_step,Nat.cast_add,add_mul]
    have le := add_le_add (ih j) (ih (j+1))
    have el : 2*(j:ℤ)+(↑(r+1:ℕ):ℤ)-q-1=2*(j:ℤ)+r-q := by push_cast; ring
    have er : 2*(j:ℤ)+(↑(r+1:ℕ):ℤ)-q+1=2*(↑(j+1:ℕ):ℤ)+r-q := by push_cast; ring
    rw [el,er]; exact le

theorem low_tail_six {q k d : ℕ} (hq : 1 ≤ q) (hk : 2*k+d ≤ q+2) :
    (bad q k:ℤ)*(d:ℤ)^6 ≤ (2:ℤ)^q * (15*(q:ℤ)^3) := by
  have bound (j : ℕ) (hj : j < k) : (d:ℤ)^6 ≤ (2*(j:ℤ)-q)^6 := by
    have h : (d:ℤ) ≤ (q:ℤ)-2*j := by omega
    have P := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℤ) d) h 6
    rw [show (2*(j:ℤ)-q)^6=((q:ℤ)-2*j)^6 by ring]
    exact P
  have H := walk_tail q k d bound q 0
  simp [mass6] at H
  have Q : (1:ℤ) ≤ q := by exact_mod_cast hq
  have excess : 15*(q:ℤ)^3-30*(q:ℤ)^2+16*q ≤ 15*(q:ℤ)^3 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr Q) (Nat.cast_nonneg (α:=ℤ) q),Nat.cast_nonneg (α:=ℤ) q]
  exact H.trans (mul_le_mul_of_nonneg_left excess (by positivity))

private theorem bad_full (q : ℕ) : ∀ k, q < k → bad q k = 2^q := by
  induction q with
  | zero => intro k hk; cases k <;> simp_all [bad]
  | succ q ih =>
    intro k hk; cases k with
    | zero => omega
    | succ k =>
      rw [bad,ih k (by omega),ih (k+1) (by omega),pow_succ]; omega

theorem bad_reflect {q k l : ℕ} (h : k+l=q+1) : bad q k+bad q l=2^q := by
  induction q generalizing k l with
  | zero =>
    have hk : k ≤ 1 := by omega
    have hl : l ≤ 1 := by omega
    interval_cases k <;> interval_cases l <;> first | rfl | omega
  | succ q ih =>
    cases k with
    | zero => rw [bad,zero_add,bad_full]; omega
    | succ k =>
      cases l with
      | zero => rw [bad,add_zero,bad_full]; omega
      | succ l =>
        have I := ih (k:=k) (l:=l+1) (by omega)
        have J := ih (k:=k+1) (l:=l) (by omega)
        simp only [bad,pow_succ]; omega

end A010033Game

namespace A010033Game
open OMA.S_oeis_a010033

noncomputable def density (q : ℕ) : ℝ := (a q:ℝ)/2^q
noncomputable def tailMass (q k : ℕ) : ℝ := (bad q k:ℝ)/2^q

theorem tail_nonneg (q k : ℕ) : 0 ≤ tailMass q k := by unfold tailMass; positivity
theorem density_nonneg (q : ℕ) : 0 ≤ density q := by unfold density; positivity

theorem tail_moment {q k d : ℕ} (hq : 1 ≤ q) (hk : 2*k+d ≤ q+2) :
    tailMass q k * (d:ℝ)^6 ≤ 15*(q:ℝ)^3 := by
  have H : (bad q k:ℝ)*(d:ℝ)^6 ≤ (2:ℝ)^q * (15*(q:ℝ)^3) := by exact_mod_cast low_tail_six hq hk
  unfold tailMass; rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

theorem density_upper {n k : ℕ} :
    (↑(k+1:ℕ):ℝ)*(density n - tailMass n k) ≤ 1 := by
  have hd : a n ≤ (a n-bad n k)+bad n k := by omega
  have hN := Nat.mul_le_mul_left (k+1) hd
  rw [Nat.mul_add] at hN
  have H : (k+1)*a n ≤ 2^n + (k+1)*bad n k := by linarith only [hN,tail_capacity n k]
  have R : (↑(k+1:ℕ):ℝ)*(a n:ℝ) ≤ (2:ℝ)^n+(↑(k+1:ℕ):ℝ)*(bad n k:ℝ) := by exact_mod_cast H
  unfold density tailMass
  rw [←sub_div,←mul_div_assoc]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

theorem density_lower {q t h l m : ℕ} (split : h+l=q) (fresh : m ≤ a t)
    (budget : (t+h+2)*m ≤ 2^t) :
    (1-tailMass q l)*((m:ℝ)/2^t) ≤ density (t+q) := by
  have count := bad_reflect (q:=q) (k:=h+1) (l:=l) (by omega)
  have R : (bad q (h+1):ℝ)+(bad q l:ℝ)=(2:ℝ)^q := by exact_mod_cast count
  have cap := prefix_capacity (q:=q) fresh budget
  have C : (bad q (h+1):ℝ)*m ≤ a (t+q) := by exact_mod_cast cap
  have eq : 1-tailMass q l = (bad q (h+1):ℝ)/2^q := by
    unfold tailMass; apply (eq_div_iff (by positivity)).2
    rw [sub_mul,one_mul,div_mul_cancel₀ _ (by positivity)]
    linarith
  rw [eq,div_mul_div_comm,density,pow_add,mul_comm ((2:ℝ)^q)]
  exact div_le_div_of_nonneg_right C (by positivity)

theorem upper_trans {f p n k e : ℝ} (hp : 0 ≤ p)
    (he : e ≤ 1/4) (hn : 0 ≤ n) (ne : 0 ≤ e)
    (scale : (1-e)*n ≤ 2*k) (tail : n*p ≤ e)
    (upper : k*(f-p) ≤ 1) : n*f ≤ 2+5*e := by
  have hp1 : 0 ≤ 1-e := by linarith
  have U : (1-e)*n*f ≤ 2+((1-e)*n)*p := by
    rcases le_total p f with h|h
    · nlinarith only [mul_le_mul_of_nonneg_right scale (sub_nonneg.mpr h),upper]
    · nlinarith only [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp1 hn) (sub_nonpos.mpr h)]
  have wt : (1-e)*(n*p) ≤ n*p := by nlinarith only [mul_nonneg ne (mul_nonneg hn hp)]
  have hi : (1-e)*(2+5*e) ≥ 2+e := by nlinarith only [mul_nonneg ne (show 0 ≤ 2-5*e by linarith)]
  by_contra! contra
  nlinarith only [mul_lt_mul_of_pos_left contra (show 0 < 1-e by linarith),U,wt,tail,hi]

theorem lower_trans {f v p n z R e : ℝ} (he : 0 ≤ e) (small : e ≤ 1/2) (hv : 0 ≤ v) (nN : 0 ≤ n)
    (scale : 2*z ≤ (1+e)*n) (tail : p ≤ e) (rounding : z*(v+R) ≥ 1)
    (roundErr : n*R ≤ e) (posR : 0 ≤ R) (lower : (1-p)*v ≤ f) :
    2-5*e ≤ n*f := by
  have W : 2 ≤ ((1+e)*n)*(v+R) := by
    nlinarith only [mul_le_mul_of_nonneg_right scale (add_nonneg hv posR),rounding]
  have D : 2-3*e ≤ n*v := by
    by_contra! neg
    have H := mul_lt_mul_of_pos_left neg (show 0 < 1+e by linarith)
    have E := mul_le_mul_of_nonneg_left roundErr (show 0 ≤ 1+e by linarith)
    nlinarith only [W,H,E,sq_nonneg e]
  have LE := mul_le_mul_of_nonneg_left lower nN
  have L := mul_le_mul_of_nonneg_left D (show 0 ≤ 1-e by linarith)
  have V := mul_nonneg (sub_nonneg.mpr tail) (mul_nonneg nN hv)
  nlinarith only [LE,L,V,sq_nonneg e]

end A010033Game

namespace A010033Game
open OMA.S_oeis_a010033

theorem density_accuracy {n t d : ℕ} {e : ℝ} (hd : t+d+5 ≤ n) (ht : t+5 ≤ d)
    (he : 0 ≤ e) (es : e ≤ 1/4) (slack : 2*(d:ℝ) ≤ e*n)
    (alltail : ∀ q, n-t ≤ q → q ≤ n → (n:ℝ)*tailMass q ((q-d)/2) ≤ e)
    (suf : 2*2^t ≤ n*a t) (roundErr : (n:ℝ)*(1/(2:ℝ)^t) ≤ e) :
    |(n:ℝ)*density n-2| ≤ 5*e := by
  let q := n-t
  let k := (n-d)/2
  let l := (q-d)/2
  let h := q-l
  let z := t+h+2
  let m := 2^t/z
  have zn : 0 < z := by dsimp [z]; omega
  have denomlo : n ≤ 2*z := by dsimp [z,h,l,q]; omega
  have denomhi : 2*z ≤ n+2*d := by dsimp [z,h,l,q]; omega
  have kup : n ≤ 2*(k+1)+d := by dsimp [k]; omega
  have lo : 2*(↑(k+1:ℕ):ℝ)+(d:ℝ) ≥ n := by exact_mod_cast kup
  have hi : 2*(z:ℝ) ≤ (n:ℝ)+2*d := by exact_mod_cast denomhi
  have U := upper_trans (tail_nonneg n k) es (Nat.cast_nonneg _) he
    (by linarith only [lo,slack,Nat.cast_nonneg (α:=ℝ) d])
    (alltail n (Nat.sub_le _ _) le_rfl) (density_upper (n:=n) (k:=k))
  have floorLo : z*m ≤ 2^t := Nat.mul_div_le _ _
  have floorHi : 2^t ≤ z*(m+1) := by
    have mm := Nat.mod_add_div (2^t) z
    have lt := Nat.mod_lt (2^t) zn
    rw [Nat.mul_succ]; dsimp [m]; omega
  have ffit : m ≤ a t := by
    have h3 := Nat.mul_le_mul_right (a t) denomlo
    apply Nat.le_of_mul_le_mul_left (show z*m ≤ z*a t from ?_) zn
    rw [Nat.mul_assoc] at h3
    omega
  have tq : t+q=n := by dsimp [q]; omega
  have L := density_lower (h:=h) (l:=l) (show h+l=q by dsimp [h,l]; omega) ffit floorLo
  rw [tq] at L
  have floorR : (2:ℝ)^t ≤ (z:ℝ)*((m:ℝ)+1) := by exact_mod_cast floorHi
  have F : 1 ≤ (z:ℝ)*((m:ℝ)/2^t+1/2^t) := by
    rw [←add_div,←mul_div_assoc]
    exact (le_div_iff₀ (by positivity)).mpr (by simpa using floorR)
  have ntail := alltail q le_rfl (Nat.sub_le _ _)
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have pbound : tailMass q l ≤ e := by nlinarith only [ntail,mul_le_mul_of_nonneg_right n1 (tail_nonneg q l)]
  have G := lower_trans he (by linarith : e ≤ 1/2) (by positivity : 0 ≤ (m:ℝ)/2^t) (Nat.cast_nonneg n)
    (by linarith only [hi,slack] : 2*(z:ℝ) ≤ (1+e)*n) pbound F roundErr (by positivity) L
  exact (abs_le.mpr ⟨by linarith,by linarith⟩)

end A010033Game

namespace A010033Game
open OMA.S_oeis_a010033

private theorem short_tail {n q u : ℕ} (uq : u^6 ≤ q) (q1 : 1 ≤ q) (qn : q ≤ n)
    (hi : n ≤ 262144 * u^8) (u0 : 0 < u) (big : 15 * 262144^4 ≤ u^2) :
    (n:ℝ)*tailMass q ((q-u^6)/2) ≤ 1/(u:ℝ)^2 := by
  have Q := tail_moment (k:=(q-u^6)/2) (d:=u^6) q1 (by omega)
  push_cast at Q
  rw [←pow_mul] at Q
  have scalar : 15*n*q^3 ≤ u^34 := calc
    15*n*q^3 ≤ 15*(262144*u^8)*(262144*u^8)^3 := by gcongr <;> omega
    _ = (15*262144^4)*u^32 := by ring
    _ ≤ u^2*u^32 := Nat.mul_le_mul_right _ big
    _ = u^34 := by ring
  have Sr : 15*(n:ℝ)*(q:ℝ)^3 ≤ (u:ℝ)^34 := by exact_mod_cast scalar
  have uR : (0:ℝ) < u := by exact_mod_cast u0
  apply (le_div_iff₀ (by positivity)).mpr
  by_contra! neg
  have N := mul_lt_mul_of_pos_right neg (show (0:ℝ)<(u:ℝ)^34 by positivity)
  nlinarith only [N,mul_le_mul_of_nonneg_left Q (Nat.cast_nonneg (α:=ℝ) n),Sr]

private theorem n_le_two_pow (j : ℕ) : j ≤ 2^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ]
    have z : 0 < 2^j := by positivity
    omega

private theorem end_capacity (j u t : ℕ) (ut : u=2^j) (tt : t=16*j) (hu : 8 ≤ u) :
    2*u^8 ≤ a t := by
  have hbase : (2:ℝ)^9 ≤ (3/2:ℝ)^16 := by norm_num
  have pw := pow_le_pow_left₀ (show 0 ≤ (2:ℝ)^9 by positivity) hbase j
  rw [←pow_mul,←pow_mul] at pw
  have ee : ((u:ℝ)^9) ≤ 4*(a t:ℝ) := calc
    (u:ℝ)^9 = (2:ℝ)^(9*j) := by rw [ut,Nat.cast_pow,Nat.cast_ofNat,←pow_mul,Nat.mul_comm j 9]
    _ ≤ (3/2:ℝ)^t := by simpa [tt] using pw
    _ ≤ 4*(a t:ℝ) := exp_lower t
  have e : u^9 ≤ 4*a t := by exact_mod_cast ee
  have l := Nat.mul_le_mul_left (u^8) hu
  rw [pow_succ u 8] at e
  omega

/-- A self-contained quantitative capacity asymptotic on overlapping dyadic
scales. The parameter u is a power of two and n is comparable with u^8. -/
theorem dyadic_capacity {n j u : ℕ} (uEq : u=2^j) (hu : 2^48 ≤ u)
    (lo : u^8 ≤ n) (hi : n ≤ 262144*u^8) :
    |(n:ℝ)*density n-2| ≤ 20/(u:ℝ)^2 := by
  let t := 16*j
  have jle : j ≤ u := uEq ▸ n_le_two_pow j
  have u1 : 1 ≤ u := by omega
  have uR : (0:ℝ) < u := by exact_mod_cast u1
  have d5 : u ≤ u^5 := by simpa using (pow_le_pow_right₀ u1 (by decide : 1 ≤ 5))
  have d6 : u ≤ u^6 := by simpa using (pow_le_pow_right₀ u1 (by decide : 1 ≤ 6))
  have u2 : u ≤ u^2 := by simpa using (pow_le_pow_right₀ u1 (by decide : 1 ≤ 2))
  have little : 16*j+5 ≤ u^6 := by
    have h := Nat.mul_le_mul (show 32 ≤ u by omega) d5
    rw [←pow_succ' u 5] at h
    change 32*u ≤ u^6 at h
    omega
  have twice : 2*u^6 ≤ u^8 := by
    have H := Nat.mul_le_mul_right (u^6) (show 2 ≤ u^2 by omega)
    convert H using 1 <;> ring
  have power : 2^t=u^16 := by rw [uEq,←pow_mul]; dsimp [t]; rw [Nat.mul_comm j 16]
  have powR : (2:ℝ)^t=(u:ℝ)^16 := by exact_mod_cast power
  have big : 15*262144^4 ≤ u^2 := by
    have W := pow_le_pow_left₀ (by decide : 0 ≤ 2^48) hu 2
    exact le_trans (by decide) W
  have nU : (u:ℝ)^8 ≤ n := by exact_mod_cast lo
  have sfit := end_capacity j u t uEq rfl (by omega)
  have fit : 2*2^t ≤ n*a t := by
    rw [power]
    calc 2*u^16 = u^8*(2*u^8) := by ring
         _ ≤ n*a t := Nat.mul_le_mul lo sfit
  have nr : n*u^2 ≤ u^16 := calc
    n*u^2 ≤ (262144*u^8)*u^2 := Nat.mul_le_mul_right _ hi
    _ = 262144*u^10 := by ring
    _ ≤ u^6*u^10 := Nat.mul_le_mul_right _ (by omega)
    _ = u^16 := by ring
  have nR : (n:ℝ)*(u:ℝ)^2 ≤ (u:ℝ)^16 := by exact_mod_cast nr
  let e : ℝ := 4/(u:ℝ)^2
  have e0 : 0 ≤ e := by dsimp [e]; positivity
  have eS : e ≤ 1/4 := by
    dsimp [e]; apply (div_le_iff₀ (by positivity)).mpr
    have uhigh : (16:ℝ) ≤ (u:ℝ)^2 := by exact_mod_cast (show 16 ≤ u^2 by omega)
    linarith
  have sz : 2*(↑(u^6:ℕ):ℝ) ≤ e*n := by
    dsimp [e]; push_cast; rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity)).mpr; nlinarith only [nU,Nat.cast_nonneg (α:=ℝ) n]
  have tails (q : ℕ) (ql : n-t ≤ q) (qh : q ≤ n) : (n:ℝ)*tailMass q ((q-u^6)/2) ≤ e := by
    have z := short_tail (u:=u) (show u^6 ≤ q by dsimp [t] at ql; omega)
      (show 1 ≤ q by dsimp [t] at ql; omega) qh hi (by omega) big
    exact z.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have roundR : (n:ℝ)*(1/(2:ℝ)^t) ≤ e := by
    rw [powR,mul_one_div]; dsimp [e]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [nR,show (0:ℝ) ≤ (u:ℝ)^16 by positivity]
  have H := density_accuracy (n:=n) (t:=t) (d:=u^6) (by dsimp [t]; omega) little e0 eS sz tails fit roundR
  calc |(n:ℝ)*density n-2| ≤ 5*e := H
       _ = 20/(u:ℝ)^2 := by dsimp [e]; ring

end A010033Game

namespace A010033Game
open OMA.S_oeis_a010033

private theorem large_scale {j : ℕ} (hj : 24 ≤ j) : 1024*j+1024 ≤ 2^j := by
  induction j,hj using Nat.le_induction with
  | base => decide
  | succ j hj ih => rw [pow_succ]; omega

theorem terminal_growth (p : ℕ) (hp : 128 ≤ p) (l : ℕ) :
    (3/2:ℝ)^l*(a p:ℝ) ≤ a (p+l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have g : 3*(a (p+l):ℝ) ≤ 2*(a (p+l+1):ℝ) := by exact_mod_cast growth_late (m:=p+l) (by omega)
    rw [pow_succ]
    calc _ = (3/2:ℝ)*((3/2:ℝ)^l*a p) := by ring
         _ ≤ (3/2:ℝ)*a (p+l) := mul_le_mul_of_nonneg_left ih (by norm_num)
         _ ≤ (a (p+l+1):ℝ) := by linarith

private theorem bad_saved {p n v : ℕ} (pv : 16*(p/32)+v ≤ n) :
    (9/8:ℝ)^v*(bad n (p/32):ℝ) ≤ 4*(a n:ℝ) := by
  let k := p/32
  have b1 : (3:ℝ)^k ≤ ((9/8:ℝ)^16)^k := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [←pow_mul] at b1
  have bound := bad_bound n k
  have c1 : (9/8:ℝ)^v*(3:ℝ)^k ≤ (9/8:ℝ)^n := calc
    _ ≤ (9/8:ℝ)^v*(9/8:ℝ)^(16*k) := mul_le_mul_of_nonneg_left b1 (by positivity)
    _ = (9/8:ℝ)^(v+16*k) := (pow_add _ _ _).symm
    _ ≤ (9/8:ℝ)^n := pow_le_pow_right₀ (by norm_num) (by dsimp [k]; omega)
  have S := mul_le_mul_of_nonneg_right c1 (show 0 ≤ (4/3:ℝ)^n by positivity)
  rw [←mul_pow,show (9/8:ℝ)*(4/3)=3/2 by norm_num] at S
  have H := exp_lower n
  nlinarith only [S,H,mul_le_mul_of_nonneg_left bound (show 0 ≤ (9/8:ℝ)^v by positivity)]

private theorem scale_saving {j v : ℕ} (hj : 24 ≤ j) (ve : v=2^j) :
    4*(v:ℝ)^32 ≤ (9/8:ℝ)^v := by
  have H : 8*(32*j+2) ≤ v := by have := large_scale hj; omega
  have two : (2:ℝ) ≤ (9/8:ℝ)^8 := by norm_num
  have pw := pow_le_pow_left₀ (show (0:ℝ)≤2 by norm_num) two (32*j+2)
  rw [←pow_mul] at pw
  calc 4*(v:ℝ)^32 = (2:ℝ)^(32*j+2) := by
         rw [ve,Nat.cast_pow,Nat.cast_ofNat,←pow_mul,Nat.mul_comm j 32,pow_add]; ring
       _ ≤ (9/8:ℝ)^(8*(32*j+2)) := pw
       _ ≤ (9/8:ℝ)^v := pow_le_pow_right₀ (by norm_num) H

/-- The finite interpolation error is polynomially smaller than the capacity. -/
theorem horizontal_rate {j v n : ℕ} (hj : 24 ≤ j) (ve : v=2^j) (lo : v^16 ≤ n) :
    (horizonSlack (n-v) n+1)*v^31 ≤ 50000*a n := by
  let p := n-v
  let k := p/32
  let Z := (320*a n/p)/(k+1)
  have big := large_scale hj
  rw [←ve] at big
  have v1 : 1 ≤ v := by omega
  have vR : (1:ℝ) ≤ v := by exact_mod_cast v1
  have v16 : 2*v ≤ v^16 := calc
    2*v ≤ v^15*v := Nat.mul_le_mul_right _ (by
      have H : v ≤ v^15 := by simpa using (pow_le_pow_right₀ v1 (by decide : 1 ≤ 15))
      omega)
    _ = v^16 := by ring
  have hp : 128 ≤ p := by dsimp [p]; omega
  have plen : p+v=n := by dsimp [p]; omega
  have sg := scale_saving hj ve
  have dens := bad_saved (p:=p) (n:=n) (v:=v) (by dsimp [p]; omega)
  have badI : bad n k*v^32 ≤ a n := by
    have W := mul_le_mul_of_nonneg_right sg (Nat.cast_nonneg (α:=ℝ) (bad n (p/32)))
    exact_mod_cast (show (bad n (p/32):ℝ)*(v:ℝ)^32 ≤ a n by linarith)
  have term : a p*v^32 ≤ a n := by
    have H := terminal_growth p hp v
    rw [plen] at H
    have step := pow_le_pow_left₀ (show 0 ≤ (9/8:ℝ) by norm_num) (show (9/8:ℝ) ≤ 3/2 by norm_num) v
    have S : (v:ℝ)^32 ≤ (3/2:ℝ)^v := by linarith [show 0 ≤ (v:ℝ)^32 by positivity]
    exact_mod_cast (show (a p:ℝ)*(v:ℝ)^32 ≤ a n by linarith [mul_le_mul_of_nonneg_right S (Nat.cast_nonneg (α:=ℝ) (a p))])
  have one : 1 ≤ a p := le_a_of_initial (wins_of_small p (by decide))
  have term1 : v^32 ≤ a n := (by simpa using Nat.mul_le_mul_right (v^32) one : v^32 ≤ a p*v^32) |>.trans term
  have dt : Z*(k+1)*p ≤ 320*a n := (Nat.mul_le_mul_right p (Nat.div_mul_le_self (320*a n/p) (k+1))).trans (Nat.div_mul_le_self (320*a n) p)
  have ks : p ≤ 32*(k+1) := by dsimp [k]; omega
  have xs : v^16 ≤ 2*p := by dsimp [p]; omega
  have fac : v^32 ≤ 128*((k+1)*p) := calc
    v^32 = v^16*v^16 := by ring
    _ ≤ (2*p)*(2*p) := Nat.mul_le_mul xs xs
    _ = 4*p*p := by ring
    _ ≤ 4*(32*(k+1))*p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ks)
    _ = 128*((k+1)*p) := by ring
  have cost : Z*v^32 ≤ 40960*a n := calc
    Z*v^32 ≤ Z*(128*((k+1)*p)) := Nat.mul_le_mul_left _ fac
    _ = 128*(Z*(k+1)*p) := by ring
    _ ≤ 128*(320*a n) := Nat.mul_le_mul_left _ dt
    _ = 40960*a n := by ring
  have tsmall : v^31 ≤ v^32 := pow_le_pow_right₀ v1 (by decide)
  have sA := (Nat.mul_le_mul_left (a p) tsmall).trans term
  have len : n-p=v := by omega
  change (a p+(n-p)*(bad n k+Z+1)+1)*v^31 ≤ 50000*a n
  rw [len,show (a p+v*(bad n k+Z+1)+1)*v^31=a p*v^31+bad n k*v^32+Z*v^32+v^32+v^31 by ring]
  omega

end A010033Game

namespace A010033Game
open OMA.S_oeis_a010033

noncomputable def slope (n : ℕ) : ℝ := density n - density (n+1)

theorem slope_id (n : ℕ) : slope n = (b n:ℝ)/(2:ℝ)^(n+1) := by
  simp only [slope,density,b,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,pow_succ]
  field_simp

theorem curvature_id (n : ℕ) : slope n-slope (n+1) = (c n:ℝ)/(2:ℝ)^(n+2) := by
  simp only [slope_id,c,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,pow_succ]
  field_simp

theorem density_error {j v n : ℕ} (hj : 24 ≤ j) (ve : v=2^j)
    (lo : v^16 ≤ n) (hi : n ≤ 262144*v^16) :
    |density n-2/(n:ℝ)| ≤ 20/(v:ℝ)^20 ∧ density n ≤ 3/(v:ℝ)^16 := by
  have u : v^2=2^(2*j) := by rw [ve,←pow_mul,Nat.mul_comm j 2]
  have big : 2^48 ≤ v^2 := by rw [u]; exact pow_le_pow_right₀ (by decide) (by omega)
  have H := dyadic_capacity (n:=n) (j:=2*j) (u:=v^2) u big (by rwa [←pow_mul]) (by rwa [←pow_mul])
  push_cast at H
  rw [←pow_mul] at H
  change |(n:ℝ)*density n-2| ≤ 20/(v:ℝ)^4 at H
  have v1 : (1:ℝ) ≤ v := by rw [ve,Nat.cast_pow,Nat.cast_ofNat]; exact one_le_pow₀ (by norm_num)
  have vpos : (0:ℝ)<v := by linarith
  have vn : (v:ℝ)^16 ≤ n := by exact_mod_cast lo
  have nn : (0:ℝ)<n := lt_of_lt_of_le (by positivity) vn
  have eq : |density n-2/(n:ℝ)| = |(n:ℝ)*density n-2|/n := by
    rw [←abs_of_pos nn,←abs_div]; rw [abs_of_pos nn]; congr 1; field_simp
  have vv : (20:ℝ) ≤ (v:ℝ)^4 := by
    have V : 2^24 ≤ v := by rw [ve]; exact pow_le_pow_right₀ (by decide) hj
    have W : v ≤ v^4 := by simpa using pow_le_pow_right₀ (show 1≤v by omega) (by decide : 1≤4)
    exact_mod_cast (show 20 ≤ v^4 by omega)
  have d3 : (n:ℝ)*density n ≤ 3 := by
    have c := (abs_le.mp H).2
    have : 20/(v:ℝ)^4 ≤ 1 := (div_le_one (by positivity)).mpr vv
    linarith
  refine ⟨?_,(le_div_iff₀ (by positivity)).mpr (by nlinarith only [d3,mul_le_mul_of_nonneg_right vn (density_nonneg n)])⟩
  rw [eq]
  calc _ ≤ (20/(v:ℝ)^4)/n := div_le_div_of_nonneg_right H nn.le
       _ ≤ (20/(v:ℝ)^4)/(v:ℝ)^16 := div_le_div_of_nonneg_left (by positivity) (by positivity) vn
       _ = 20/(v:ℝ)^20 := by rw [div_div]; congr 1; ring

theorem slope_rate {j v n : ℕ} (hj : 24 ≤ j) (ve : v=2^j)
    (lo : v^16 ≤ n) (hi : n ≤ 262144*v^16) :
    slope n-slope (n+1) ≤ 10000000/(v:ℝ)^47 := by
  have vNat : 2^24 ≤ v := by rw [ve]; exact pow_le_pow_right₀ (by decide) hj
  have vhi : 2*v ≤ v^16 := calc
    2*v ≤ v^15*v := Nat.mul_le_mul_right _ (by
      have V : v ≤ v^15 := by simpa using pow_le_pow_right₀ (show 1≤v by omega) (by decide : 1≤15)
      omega)
    _ = v^16 := by ring
  have v1 : (1:ℝ) ≤ v := by exact_mod_cast (show 1≤v by omega)
  have vp : (0:ℝ)<v := by linarith
  have v31 : (v:ℝ)^31 ≤ (v:ℝ)^32 := pow_le_pow_right₀ v1 (by decide)
  have bN : (0:ℝ) ≤ (b n:ℝ) := by rw [←show (defect n:ℝ)=(b n:ℝ) by exact_mod_cast defect_cast n]; positivity
  have aP : (0:ℝ) < a n := by exact_mod_cast (le_a_of_initial (wins_of_small n (by decide)) : 1 ≤ a n)
  have bh := scaled_defect n (by omega)
  have vn : (v:ℝ)^16 ≤ n := by exact_mod_cast lo
  have bb : (b n:ℝ)*(v:ℝ)^16 ≤ 64*(a n:ℝ) := by linarith [mul_le_mul_of_nonneg_right vn bN]
  have bs := pow_le_pow_left₀ (mul_nonneg bN (by positivity)) bb 2
  let t := horizonSlack (n-v) n+1
  have ts : (t:ℝ)*(v:ℝ)^31 ≤ 50000*(a n:ℝ) := by exact_mod_cast horizontal_rate hj ve lo
  have S := second_horizon (p:=n-v) (n:=n) (by omega) (Nat.sub_le _ _) (by omega)
  change (a n:ℝ)*(c n:ℝ) ≤ 4*(b n:ℝ)^2+12*(a n:ℝ)*(t:ℝ) at S
  have bound : (c n:ℝ)*(v:ℝ)^31 ≤ 1000000*(a n:ℝ) := by
    apply le_of_mul_le_mul_left (a:= (a n:ℝ)) ?_ aP
    nlinarith only [mul_le_mul_of_nonneg_right S (show (0:ℝ)≤(v:ℝ)^31 by positivity),
      mul_le_mul_of_nonneg_left ts aP.le,bs,mul_le_mul_of_nonneg_left v31 (sq_nonneg (b n:ℝ)),
      sq_nonneg (a n:ℝ)]
  have dens := (density_error hj ve lo hi).2
  have D := (le_div_iff₀ (show (0:ℝ)<(v:ℝ)^16 by positivity)).mp dens
  change (a n:ℝ)/(2:ℝ)^n*(v:ℝ)^16 ≤ 3 at D
  rw [div_mul_eq_mul_div] at D
  have DF := (div_le_iff₀ (by positivity)).mp D
  rw [curvature_id]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [pow_add (2:ℝ) n 2]
  nlinarith only [mul_le_mul_of_nonneg_right bound (show (0:ℝ)≤(v:ℝ)^16 by positivity),DF,
    show (0:ℝ) ≤ (2:ℝ)^n by positivity]

end A010033Game

namespace A010033Game
open OMA.S_oeis_a010033

private theorem telescopes (l h : ℕ) {K : ℝ} (hK : 0 ≤ K)
    (rate : ∀ i < h, slope (l+i)-slope (l+i+1) ≤ K) :
    slope l ≤ slope (l+h)+(h:ℝ)*K ∧
    (h:ℝ)*slope l ≤ density l-density (l+h)+(h:ℝ)^2*K ∧
    density l-density (l+h) ≤ (h:ℝ)*slope (l+h)+(h:ℝ)^2*K := by
  induction h with
  | zero => simp
  | succ h ih =>
    obtain ⟨p0,p1,p2⟩ := ih (fun i hi => rate i (by omega))
    have step := rate h (by omega)
    have vals : slope (l+h) = density (l+h)-density (l+h+1) := rfl
    have inc : (h:ℝ) * slope (l+h) ≤ (h:ℝ)*(slope (l+h+1)+K) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    push_cast
    change slope l ≤ slope (l+h+1)+((h:ℝ)+1)*K ∧
      ((h:ℝ)+1)*slope l ≤ density l-density (l+h+1)+((h:ℝ)+1)^2*K ∧
      density l-density (l+h+1) ≤ ((h:ℝ)+1)*slope (l+h+1)+((h:ℝ)+1)^2*K
    constructor
    · linarith
    constructor <;> nlinarith only [p0,p1,p2,step,vals,inc,mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) hK,hK]

private theorem inverse_differences {x h : ℝ} (hpos : 0 < h) (hx : h < x) :
    2/x-2/(x+h) ≤ h*(2/x^2) ∧ h*(2/x^2) ≤ 2/(x-h)-2/x := by
  have x0 : 0 < x := hpos.trans hx
  have l0 : 0 < x-h := sub_pos.mpr hx
  have r0 : 0 < x+h := add_pos x0 hpos
  have E1 : 2/x-2/(x+h)=h*(2/(x*(x+h))) := by field_simp; ring
  have E2 : 2/(x-h)-2/x=h*(2/((x-h)*x)) := by field_simp; ring
  rw [E1,E2]
  constructor
  · apply mul_le_mul_of_nonneg_left _ hpos.le
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith only [mul_nonneg x0.le hpos.le]
  · apply mul_le_mul_of_nonneg_left _ hpos.le
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith only [mul_nonneg x0.le hpos.le]

theorem window_bound {n h : ℕ} {K E : ℝ} (hpos : 0 < h) (hl : h < n) (hK : 0 ≤ K)
    (approximation : ∀ m, n-h ≤ m → m ≤ n+h → |density m-2/(m:ℝ)| ≤ E)
    (rate : ∀ m, n-h ≤ m → m < n+h → slope m-slope (m+1) ≤ K) :
    |slope n-2/(n:ℝ)^2| ≤ 2*E/h+(h:ℝ)*K := by
  have rr := telescopes n h hK (fun i hi => rate (n+i) (by omega) (by omega))
  have ll := telescopes (n-h) h hK (fun i hi => rate (n-h+i) (by omega) (by omega))
  rw [show n-h+h=n by omega] at ll
  have C := abs_le.mp (approximation n (by omega) (by omega))
  have A := abs_le.mp (approximation (n-h) (by omega) (by omega))
  have B := abs_le.mp (approximation (n+h) (by omega) (by omega))
  rw [Nat.cast_add] at B
  rw [Nat.cast_sub hl.le] at A
  have hR : (0:ℝ)<h := by exact_mod_cast hpos
  have nR : (h:ℝ)<n := by exact_mod_cast hl
  obtain ⟨I,J⟩ := inverse_differences hR nR
  have cancel : (h:ℝ)*(2*E/h)=2*E := by field_simp
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left (a:=(h:ℝ)) _ hR
    linarith only [ll.2.2,J,A.1,C.2,cancel]
  · apply le_of_mul_le_mul_left (a:=(h:ℝ)) _ hR
    linarith only [rr.2.1,I,B.1,C.2,cancel]

end A010033Game

namespace A010033Game
open OMA.S_oeis_a010033 Filter Topology

private theorem scale_increases (j : ℕ) : j ≤ 2^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    have pos : 0 < 2^j := by positivity
    rw [pow_succ]; omega

private theorem select_scale (J n : ℕ) (lower : 2*(2^J)^16 ≤ n) :
    ∃ j ≥ J, 2*(2^j)^16 ≤ n ∧ n ≤ 131072*(2^j)^16 := by
  let S := (Finset.range (n+1)).filter (fun i : ℕ => 2*(2^i)^16 ≤ n)
  have small {i : ℕ} (h : 2*(2^i)^16 ≤ n) : i ≤ n := by
    have one : 1 ≤ 2^i := Nat.one_le_pow _ _ (by decide)
    have pow : 2^i ≤ (2^i)^16 := by simpa using pow_le_pow_right₀ one (by decide : 1≤16)
    have := scale_increases i; omega
  have hj : J ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := small lower; omega),lower⟩
  let j := S.max' ⟨J,hj⟩
  have mem : j ∈ S := Finset.max'_mem _ _
  have large : J ≤ j := Finset.le_max' _ _ hj
  have lo := (Finset.mem_filter.mp mem).2
  have top : n < 2*(2^(j+1))^16 := by
    by_contra! rev
    have ins : j+1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := small rev; omega),rev⟩
    have imp : j+1 ≤ j := Finset.le_max' _ _ ins
    omega
  refine ⟨j,large,lo,?_⟩
  rw [pow_succ 2 j,mul_pow] at top
  omega

theorem dyadic_slope {n j v : ℕ} (hj : 24 ≤ j) (ve : v=2^j)
    (lo : 2*v^16 ≤ n) (hi : n ≤ 131072*v^16) :
    |(n:ℝ)^2*slope n-2| ≤ 1000000000000000000/(v:ℝ) := by
  have v1 : 1 ≤ v := by rw [ve]; exact Nat.one_le_pow _ _ (by decide)
  have vp : (0:ℝ)<v := by exact_mod_cast v1
  have hpos : 0 < v^14 := by positivity
  have sz : v^14 ≤ v^16 := pow_le_pow_right₀ v1 (by decide)
  have cover (m : ℕ) (ha : n-v^14 ≤ m) (hb : m ≤ n+v^14) :
      v^16 ≤ m ∧ m ≤ 262144*v^16 := by omega
  let E : ℝ := 20/(v:ℝ)^20
  let K : ℝ := 10000000/(v:ℝ)^47
  have W := window_bound (n:=n) (h:=v^14) (E:=E) (K:=K) hpos (by omega)
    (by dsimp [K]; positivity) (fun m h1 h2 =>
      (density_error hj ve (cover m h1 h2).1 (cover m h1 h2).2).1)
    (fun m h1 h2 => slope_rate hj ve (cover m h1 h2.le).1 (cover m h1 h2.le).2)
  push_cast at W
  have err : 2*E/(v:ℝ)^14+(v:ℝ)^14*K ≤ 10000040/(v:ℝ)^33 := by
    dsimp [E,K]
    field_simp
    have vr : (1:ℝ) ≤ v := by exact_mod_cast v1
    first | nlinarith only [vr] | positivity
  have nn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have nr : (n:ℝ) ≤ 131072*(v:ℝ)^16 := by exact_mod_cast hi
  have nr2 := pow_le_pow_left₀ nn.le nr 2
  have exp : |(n:ℝ)^2*slope n-2| = (n:ℝ)^2 * |slope n-2/(n:ℝ)^2| := by
    rw [←abs_of_pos (sq_pos_of_pos nn),←abs_mul,abs_of_pos (sq_pos_of_pos nn)]
    congr 1; field_simp
  rw [exp]
  apply (mul_le_mul_of_nonneg_left (W.trans err) (sq_nonneg (n:ℝ))).trans
  rw [←mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) vp).mpr
  nlinarith only [mul_le_mul_of_nonneg_right nr2 vp.le,show (0:ℝ)≤(v:ℝ)^33 by positivity]

theorem normalized_slope_limit :
    Tendsto (fun n : ℕ => (n:ℝ)^2*slope n) atTop (𝓝 2) := by
  rw [Metric.tendsto_atTop]
  intro e he
  obtain ⟨k,hk⟩ := exists_nat_gt ((1000000000000000000:ℝ)/e)
  let J := max k 24
  refine ⟨2*(2^J)^16,?_⟩
  intro n hn
  obtain ⟨j,hj,lo,hi⟩ := select_scale J n hn
  let v := 2^j
  have vv : k ≤ v := by have := scale_increases j; dsimp [J] at hj; omega
  have vpos : 0 < v := by dsimp [v]; positivity
  have vr : (0:ℝ)<v := by exact_mod_cast vpos
  have K : (k:ℝ) ≤ v := by exact_mod_cast vv
  have H := dyadic_slope (j:=j) (v:=v) (by dsimp [J] at hj; omega) rfl lo hi
  rw [Real.dist_eq]
  apply H.trans_lt
  exact (div_lt_iff₀ vr).mpr (by linarith [((div_lt_iff₀ he).mp hk),mul_le_mul_of_nonneg_right K he.le])

end A010033Game

namespace A010033Game
open OMA.S_oeis_a010033 Filter Topology Asymptotics

theorem final_limit (strict : ∀ n : ℕ, 4 ≤ n → 0 < b n) :
    (fun n => (c n:ℝ)) =o[atTop] (fun n => (b n:ℝ)) := by
  let F := fun n : ℕ => (n:ℝ)^2*slope n
  have U : Tendsto F atTop (𝓝 2) := normalized_slope_limit
  have V : Tendsto (fun n => F (n+1)) atTop (𝓝 2) := U.comp (tendsto_add_atTop_nat 1)
  have r1 : Tendsto (fun n => F (n+1)/F n) atTop (𝓝 1) := by
    change Tendsto ((fun n : ℕ => F (n+1)) / F) atTop (𝓝 1)
    simpa using V.div U (by norm_num : (2:ℝ)≠0)
  have r2 := (tendsto_natCast_div_add_atTop (1:ℝ)).pow 2
  have r3 : Tendsto (fun n : ℕ => (F (n+1)/F n)*((n:ℝ)/(n+1))^2) atTop (𝓝 1) := by simpa using r1.mul r2
  have nz (n : ℕ) (hn : 4 ≤ n) : (b n:ℝ)≠0 := by
    exact_mod_cast (ne_of_gt (strict n hn))
  have S : Tendsto (fun n => slope (n+1)/slope n) atTop (𝓝 1) := by
    apply r3.congr'
    filter_upwards [eventually_ge_atTop 4] with n hn
    have nn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have np : (0:ℝ)<(n:ℝ)+1 := by positivity
    have gg : slope n≠0 := by rw [slope_id]; exact div_ne_zero (nz n hn) (by positivity)
    dsimp [F]; push_cast
    field_simp
  apply (isLittleO_iff_tendsto' ?_).mpr
  · have T : Tendsto (fun n => 2*(1-slope (n+1)/slope n)) atTop (𝓝 0) := by
      have HH := (tendsto_const_nhds (x:=(2:ℝ))).mul ((tendsto_const_nhds (x:=(1:ℝ))).sub S)
      simpa using HH
    apply T.congr'
    filter_upwards [eventually_ge_atTop 4] with n hn
    have bn := nz n hn
    simp only [slope_id,c,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,pow_succ]
    field_simp
  · filter_upwards [eventually_ge_atTop 4] with n hn eq
    exact False.elim (nz n hn eq)

end A010033Game

theorem OMA.solution : type_of% @OMA.S_oeis_a010033.main := by
  obtain ⟨first,strict,at_one,at_three⟩ := A010033Game.all_except_second_limit
  exact ⟨first,strict,at_one,at_three,A010033Game.final_limit (fun n hn => strict n (by omega) (by omega))⟩
