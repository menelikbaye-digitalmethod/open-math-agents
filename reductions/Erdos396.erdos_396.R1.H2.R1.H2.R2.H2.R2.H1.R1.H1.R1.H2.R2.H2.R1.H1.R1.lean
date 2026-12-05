import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R2_H2_R1

/-! Count rejected windows by assigning disjoint intervals of codes to their square witnesses. -/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1

open Finset

private theorem window_count (A : Finset ℕ) (M : ℕ)
    (W : ℕ → ℕ → Prop) (base : ℕ → ℕ)
    (hbound : ∀ p u, W p u → 0 < base p + u ∧ base p + u ≤ M)
    (hsep : ∀ p u q v, W p u → W q v → p < q → base p + u ≠ base q + v)
    (hw : ∀ m ∈ A, ∃ p u : ℕ, W p u ∧ p^2 * u ∈ Icc (m-8) (m+9)) :
    A.card ≤ 18 * M := by
  classical
  have hex (m : ℕ) : ∃ w : ℕ × ℕ, m ∈ A →
      W w.1 w.2 ∧ w.1^2 * w.2 ∈ Icc (m-8) (m+9) := by
    by_cases hm : m ∈ A
    · obtain ⟨p, u, hW, ht⟩ := hw m hm
      exact ⟨(p, u), fun _ => ⟨hW, ht⟩⟩
    · exact ⟨(0, 0), fun ha => (hm ha).elim⟩
  choose w hw' using hex
  let t (m : ℕ) := (w m).1^2 * (w m).2
  let f (m : ℕ) := (m+9-t m, base (w m).1 + (w m).2)
  let R := (range 18).product (Ico 1 (M+1))
  have hmap : ∀ m ∈ A, f m ∈ R := by
    intro m hm
    obtain ⟨hW, ht⟩ := hw' m hm
    change t m ∈ Icc (m-8) (m+9) at ht
    obtain ⟨hl, hr⟩ := mem_Icc.mp ht
    obtain ⟨hc0, hcM⟩ := hbound _ _ hW
    change (m+9-t m, base (w m).1 + (w m).2) ∈
      (range 18).product (Ico 1 (M+1))
    exact mem_product.mpr
      ⟨mem_range.mpr (by omega), mem_Ico.mpr ⟨by omega, by omega⟩⟩
  have hinj : Set.InjOn f (↑A : Set ℕ) := by
    intro m hm n hn he
    change m ∈ A at hm
    change n ∈ A at hn
    obtain ⟨hWm, htm⟩ := hw' m hm
    obtain ⟨hWn, htn⟩ := hw' n hn
    have hc : base (w m).1 + (w m).2 = base (w n).1 + (w n).2 :=
      congrArg Prod.snd he
    have hp : (w m).1 = (w n).1 := by
      rcases lt_trichotomy (w m).1 (w n).1 with hlt | heq | hgt
      · exact (hsep _ _ _ _ hWm hWn hlt hc).elim
      · exact heq
      · exact (hsep _ _ _ _ hWn hWm hgt hc.symm).elim
    have hu : (w m).2 = (w n).2 := by
      rw [hp] at hc
      omega
    have hsite : t m = t n := by
      change (w m).1^2 * (w m).2 = (w n).1^2 * (w n).2
      rw [hp, hu]
    have hoff : m+9-t m = n+9-t n := congrArg Prod.fst he
    have htm' : t m ≤ m+9 := (mem_Icc.mp htm).2
    have htn' : t n ≤ n+9 := (mem_Icc.mp htn).2
    omega
  calc
    A.card ≤ R.card := Finset.card_le_card_of_injOn f hmap hinj
    _ = 18 * M := by simp [R, Finset.card_product, Nat.card_Ico]

private theorem count_small (A : Finset ℕ) (h : ℕ)
    (hw : ∀ m ∈ A, ∃ p u : ℕ, (0 < u ∧ u < p ∧ p ≤ h) ∧
      p^2 * u ∈ Icc (m-8) (m+9)) :
    A.card ≤ 18 * h^2 := by
  have upper (p u : ℕ) (hp : 0 < p) (hu : u ≤ h) :
      (p-1)*h + u ≤ p*h := by
    calc
      (p-1)*h + u ≤ (p-1)*h + h := Nat.add_le_add_left hu _
      _ = (p-1+1)*h := by ring
      _ = p*h := by rw [show p-1+1 = p by omega]
  refine window_count A (h^2) (fun p u => 0 < u ∧ u < p ∧ p ≤ h)
    (fun p => (p-1)*h) ?_ ?_ hw
  · rintro p u ⟨hu, hup, hp⟩
    refine ⟨by omega, (upper p u (by omega) (by omega)).trans ?_⟩
    simpa only [pow_two] using Nat.mul_le_mul_right h hp
  · rintro p u q v ⟨hu, hup, hp⟩ ⟨hv, hvq, hq⟩ hpq he
    change (p-1)*h + u = (q-1)*h + v at he
    have hleft := upper p u (by omega) (by omega)
    have hgap := Nat.mul_le_mul_right h (show p ≤ q-1 by omega)
    omega

private theorem div_antitone {X d e : ℕ} (hd : 0 < d) (hde : d ≤ e) :
    X/e ≤ X/d :=
  (Nat.le_div_iff_mul_le hd).2
    ((Nat.mul_le_mul_left (X/e) hde).trans (Nat.div_mul_le_self X e))

private theorem count_large (A : Finset ℕ) (X h : ℕ) (hh : 0 < h)
    (hw : ∀ m ∈ A, ∃ p u : ℕ, (0 < u ∧ h < p ∧ p^2 * u ≤ X) ∧
      p^2 * u ∈ Icc (m-8) (m+9)) :
    A.card ≤ 18 * (X/h) := by
  have upper (p u : ℕ) (hp : 1 < p) (hx : p^2 * u ≤ X) :
      X/p + u ≤ X/(p-1) := by
    have hu : u*(p-1) ≤ X/p := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < p)).2
      calc
        (u*(p-1))*p ≤ (u*p)*p :=
          Nat.mul_le_mul_right p (Nat.mul_le_mul_left u (Nat.sub_le p 1))
        _ = p^2*u := by ring
        _ ≤ X := hx
    apply (Nat.le_div_iff_mul_le (by omega : 0 < p-1)).2
    calc
      (X/p + u)*(p-1) = (X/p)*(p-1) + u*(p-1) := by ring
      _ ≤ (X/p)*(p-1) + X/p := Nat.add_le_add_left hu _
      _ = (X/p)*(p-1+1) := by ring
      _ = (X/p)*p := by rw [show p-1+1 = p by omega]
      _ ≤ X := Nat.div_mul_le_self X p
  refine window_count A (X/h) (fun p u => 0 < u ∧ h < p ∧ p^2*u ≤ X)
    (fun p => X/p) ?_ ?_ hw
  · rintro p u ⟨hu, hp, hx⟩
    change 0 < X/p + u ∧ X/p + u ≤ X/h
    have hu_le : u ≤ X/p + u := by
      simpa only [Nat.zero_add] using Nat.add_le_add_right (Nat.zero_le (X/p)) u
    exact ⟨lt_of_lt_of_le hu hu_le, (upper p u (by omega) hx).trans
      (div_antitone hh (show h ≤ p-1 by omega))⟩
  · rintro p u q v ⟨hu, hp, hx⟩ ⟨hv, hq, hy⟩ hpq he
    change X/p + u = X/q + v at he
    have hright := upper q v (by omega) hy
    have hgap := div_antitone (X := X) (d := p) (e := q-1) (by omega) (by omega)
    omega

def H1 : Prop := by
  classical
  exact ∃ D : ℕ, ∀ k : ℕ, 3 ≤ k → ∃ J : ℕ, ∀ N ≥ J, ∀ h : ℕ,
    (h-1)^3 < N+8 → N+8 ≤ h^3 →
    let Q (t p : ℕ) := ∀ q : ℕ, q.Prime → q ∣ t → q ≤ p
    let P (m : ℕ) (C : ℕ → ℕ → Prop) :=
      ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → p ∣ t → 17 < p → C t p
    let S := (range N).filter (fun m => 9 ≤ m ∧
      P m (fun t p => Q t p → p^2 ≤ 2*t))
    let T := S.filter (fun m => P m (fun t p => N < p^k → Q t p → t < p^3))
    let G := T.filter (fun m => P m (fun t p =>
      N < p^k → Q t p → p^2 ∣ t → p^2*(p+1) ≤ 2*t))
    T.card < 72*h^2 →
      (T.filter (fun m => ∃ p ≤ h, N < p^k ∧
        ∃ t ∈ Icc (m-8) (m+9), p.Prime ∧ p ∣ t ∧ 17 < p ∧ Q t p ∧
          p^2 ∣ t ∧ 2*t < p^2*(p+1))).card ≤ D * G.card

def H2 : Prop := by
  classical
  exact ∃ D : ℕ, ∀ k : ℕ, 3 ≤ k → ∃ J : ℕ, ∀ N ≥ J, ∀ h : ℕ,
    (h-1)^3 < N+8 → N+8 ≤ h^3 →
    let Q (t p : ℕ) := ∀ q : ℕ, q.Prime → q ∣ t → q ≤ p
    let P (m : ℕ) (C : ℕ → ℕ → Prop) :=
      ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → p ∣ t → 17 < p → C t p
    let S := (range N).filter (fun m => 9 ≤ m ∧
      P m (fun t p => Q t p → p^2 ≤ 2*t))
    let T := S.filter (fun m => P m (fun t p => N < p^k → Q t p → t < p^3))
    let G := T.filter (fun m => P m (fun t p =>
      N < p^k → Q t p → p^2 ∣ t → p^2*(p+1) ≤ 2*t))
    T.card < 72*((N+8)/h) →
      (T.filter (fun m => ∃ p : ℕ, h < p ∧ N < p^k ∧
        ∃ t ∈ Icc (m-8) (m+9), p.Prime ∧ p ∣ t ∧ 17 < p ∧ Q t p ∧
          p^2 ∣ t ∧ 2*t < p^2*(p+1))).card ≤ D * G.card

theorem main :
    H1 → H2 →
      OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R2_H2_R1.H1 := by
  classical
  intro hlow hhigh
  unfold H1 at hlow
  unfold H2 at hhigh
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R2_H2_R1.H1
  obtain ⟨D1, hD1⟩ := hlow
  obtain ⟨D2, hD2⟩ := hhigh
  refine ⟨2 + 2*D1 + 2*D2, fun k hk => ?_⟩
  obtain ⟨J1, hJ1⟩ := hD1 k hk
  obtain ⟨J2, hJ2⟩ := hD2 k hk
  refine ⟨max J1 J2, fun N hN => ?_⟩
  let X := N+8
  have hX : 1 ≤ X := by
    change 1 ≤ N+8
    omega
  have hex : ∃ n : ℕ, X ≤ n^3 := by
    refine ⟨X, ?_⟩
    calc
      X = X*(1*1) := by simp
      _ ≤ X*(X*X) := Nat.mul_le_mul_left X (Nat.mul_le_mul hX hX)
      _ = X^3 := by ring
  let h := Nat.find hex
  have hhi : N+8 ≤ h^3 := Nat.find_spec hex
  have hh : 0 < h := by
    by_contra hn
    have hz : h = 0 := by omega
    have hz3 : h^3 = 0 := by norm_num [hz]
    omega
  have hlo : (h-1)^3 < N+8 := by
    by_contra hn
    have hle : X ≤ (h-1)^3 := le_of_not_gt hn
    have hmin : h ≤ h-1 := Nat.find_min' hex hle
    omega

  let Q (t p : ℕ) := ∀ q : ℕ, q.Prime → q ∣ t → q ≤ p
  let P (m : ℕ) (C : ℕ → ℕ → Prop) :=
    ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → p ∣ t → 17 < p → C t p
  let S := (range N).filter (fun m => 9 ≤ m ∧
    P m (fun t p => Q t p → p^2 ≤ 2*t))
  let T := S.filter (fun m => P m (fun t p => N < p^k → Q t p → t < p^3))
  let G := T.filter (fun m => P m (fun t p =>
    N < p^k → Q t p → p^2 ∣ t → p^2*(p+1) ≤ 2*t))
  let B (m p : ℕ) := N < p^k ∧
    ∃ t ∈ Icc (m-8) (m+9), p.Prime ∧ p ∣ t ∧ 17 < p ∧ Q t p ∧
      p^2 ∣ t ∧ 2*t < p^2*(p+1)
  let L := T.filter (fun m => ∃ p ≤ h, B m p)
  let R := T.filter (fun m => ∃ p : ℕ, h < p ∧ B m p)
  change T.card ≤ (2 + 2*D1 + 2*D2) * G.card

  have hcover : T ⊆ G ∪ (L ∪ R) := by
    intro m hm
    by_cases hb : ∃ p : ℕ, B m p
    · obtain ⟨p, hp⟩ := hb
      by_cases hp' : p ≤ h
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hm, p, hp', hp⟩))
      · exact mem_union_right _ (mem_union_right _
          (mem_filter.mpr ⟨hm, p, not_le.mp hp', hp⟩))
    · refine mem_union_left _ (mem_filter.mpr ⟨hm, ?_⟩)
      intro t ht p hp hpt h17 hcut hmax hsq
      by_contra hf
      exact hb ⟨p, hcut, t, ht, hp, hpt, h17, hmax, hsq, not_le.mp hf⟩
  have hcards : T.card ≤ G.card + L.card + R.card := by
    have h0 := (card_le_card hcover).trans (card_union_le G (L ∪ R))
    have h1 := card_union_le L R
    omega

  have hwitness : ∀ m ∈ T, ∀ p, B m p → ∃ u : ℕ,
      0 < u ∧ u < p ∧ p^2*u ≤ X ∧ p^2*u ∈ Icc (m-8) (m+9) := by
    intro m hm p hb
    have hmS : m ∈ S := (mem_filter.mp hm).1
    obtain ⟨hmr, h9, _⟩ := mem_filter.mp hmS
    have hmN := mem_range.mp hmr
    obtain ⟨_, t, ht, _, _, _, _, hsq, hbad⟩ := hb
    obtain ⟨u, rfl⟩ := hsq
    obtain ⟨ht0, ht1⟩ := mem_Icc.mp ht
    have hu : 0 < u := by
      by_contra hn
      have hz : u = 0 := by omega
      rw [hz, Nat.mul_zero] at ht0
      omega
    have hup : u < p := by
      by_contra hn
      have hj := Nat.mul_le_mul_left (p^2) (show p+1 ≤ 2*u by omega)
      have he : p^2 * (2*u) = 2*(p^2*u) := by ring
      rw [he] at hj
      exact (not_lt_of_ge hj) hbad
    exact ⟨u, hu, hup, by change p^2*u ≤ N+8; omega, ht⟩

  have hL : 4 * L.card ≤ T.card + 4 * (D1 * G.card) := by
    by_cases hs : T.card < 72*h^2
    · have hb := hJ1 N ((le_max_left J1 J2).trans hN) h hlo hhi
      change T.card < 72*h^2 → L.card ≤ D1 * G.card at hb
      have hb' := hb hs
      omega
    · have hb : L.card ≤ 18*h^2 := by
        apply count_small
        intro m hm
        obtain ⟨hmT, p, hph, hp⟩ := mem_filter.mp hm
        obtain ⟨u, hu, hup, _, ht⟩ := hwitness m hmT p hp
        exact ⟨p, u, ⟨hu, hup, hph⟩, ht⟩
      omega
  have hR : 4 * R.card ≤ T.card + 4 * (D2 * G.card) := by
    by_cases hs : T.card < 72*(X/h)
    · have hb := hJ2 N ((le_max_right J1 J2).trans hN) h hlo hhi
      change T.card < 72*(X/h) → R.card ≤ D2 * G.card at hb
      have hb' := hb hs
      omega
    · have hb : R.card ≤ 18*(X/h) := by
        apply count_large R X h hh
        intro m hm
        obtain ⟨hmT, p, hph, hp⟩ := mem_filter.mp hm
        obtain ⟨u, hu, _, hx, ht⟩ := hwitness m hmT p hp
        exact ⟨p, u, ⟨hu, hph, hx⟩, ht⟩
      omega
  calc
    T.card ≤ 2 * G.card + 2 * (D1 * G.card) + 2 * (D2 * G.card) := by omega
    _ = (2 + 2*D1 + 2*D2) * G.card := by ring

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1
