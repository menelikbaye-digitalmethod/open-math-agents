import OMAStatements.S_mo_165093

/-!
Pálvölgyi's even-splitting conjecture for the Rényi–Ulam game.
Credit: @UlteriorAI. Source: D. Pálvölgyi, Three halving conjectures in combinatorial
search, Conjecture 1 (https://domotorp.web.elte.hu/cikkek/searchconjectures.pdf).
The volume used below is Berlekamp's count of possible answer transcripts.
Douglas Zare suggested the large-truthful-class regime on MathOverflow 165093.
KoaOkano and dtcrb discussed truthful-candidate capacity on the problem desk.
-/

namespace OMA.R_mo_165093_R1

open OMA.S_mo_165093

private theorem prev_add {e : ℕ} (a b : Fin (e + 1) → ℕ) : prev (a + b) = prev a + prev b := by
  funext i
  by_cases hi : i.val = 0 <;> simp [prev, hi]

private theorem prev_zero {e : ℕ} : prev (0 : Fin (e + 1) → ℕ) = 0 := by
  funext i
  simp [prev]

private theorem sum_prev_le {e : ℕ} (s : Fin (e + 1) → ℕ) : ∑ i, prev s i ≤ ∑ i, s i := by
  rw [Fin.sum_univ_succ (prev s), Fin.sum_univ_castSucc s]
  have hs (i : Fin e) : prev s i.succ = s i.castSucc := by
    simp [prev]
    rfl
  rw [show prev s 0 = 0 by rfl, zero_add]
  simp only [hs]
  exact Nat.le_add_right _ _

private theorem yes_parts {e : ℕ} (a b : Fin (e + 1) → ℕ) : yesState (a + b) a = a + prev b := by
  funext i
  simp [yesState, prev_add]

private theorem no_parts {e : ℕ} (a b : Fin (e + 1) → ℕ) : noState (a + b) a = b + prev a := by
  funext i
  simp [noState]

private theorem win_parts {e k : ℕ} {a b : Fin (e + 1) → ℕ}
    (hy : Win k (a + prev b)) (hn : Win k (b + prev a)) : Win (k + 1) (a + b) := by
  apply Or.inr
  exact ⟨a, fun i => Nat.le_add_right _ _, yes_parts a b ▸ hy, no_parts a b ▸ hn⟩

private theorem terminal_win {e : ℕ} (k : ℕ) {s : Fin (e + 1) → ℕ} (h : ∑ i, s i ≤ 1) :
    Win k s := by
  cases k with
  | zero => exact h
  | succ => exact Or.inl h

private theorem win_split {e k : ℕ} {s : Fin (e + 1) → ℕ} (h : Win (k + 1) s) :
    ∃ a b : (Fin (e + 1) → ℕ), s = a + b ∧ Win k (a + prev b) ∧ Win k (b + prev a) := by
  rcases h with ht | ⟨q,hq,hy,hn⟩
  · refine ⟨s, 0, by simp, ?_, ?_⟩
    · simpa [prev_zero] using terminal_win k ht
    · simpa using terminal_win k ((sum_prev_le s).trans ht)
  · have hs : s = q + (s - q) := by
      funext i
      exact (Nat.add_sub_of_le (hq i)).symm
    exact ⟨q, s - q, hs, by rwa [hs, yes_parts] at hy, by rwa [hs, no_parts] at hn⟩

private theorem prev_pennies (e n : ℕ) : prev (Pi.single (Fin.last e) n) = 0 := by
  funext i
  by_cases hi : i.val = 0
  · simp [prev, hi]
  · have hne : (⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ : Fin (e + 1)) ≠ Fin.last e := by
      intro he
      have := congrArg Fin.val he
      simp only [Fin.val_last] at this
      have := i.isLt
      omega
    simp [prev, hi, Pi.single_eq_of_ne hne]

private theorem pennies_add (e m n : ℕ) :
    (Pi.single (Fin.last e) (m + n) : Fin (e + 1) → ℕ) =
      Pi.single (Fin.last e) m + Pi.single (Fin.last e) n := by
  funext i
  by_cases hi : i = Fin.last e <;> simp [hi]

private theorem erase_decomp {e : ℕ} (s : Fin (e + 1) → ℕ) :
    s = Function.update s (Fin.last e) 0 + Pi.single (Fin.last e) (s (Fin.last e)) := by
  funext i
  by_cases hi : i = Fin.last e <;> simp [hi, Function.update]

section TranscriptVolume

variable {e : ℕ} {volume : ℕ → (Fin (e + 1) → ℕ) → ℕ}
    (baseV : ∀ s, volume 0 s = ∑ i, s i)
    (stepV : ∀ k s, volume (k + 1) s = volume k s + volume k (prev s))

include baseV stepV

private theorem volume_add (k : ℕ) (a b : Fin (e + 1) → ℕ) :
    volume k (a + b) = volume k a + volume k b := by
  induction k generalizing a b with
  | zero => simp [baseV, Finset.sum_add_distrib]
  | succ k ih => simp only [stepV, prev_add, ih]; omega

private theorem volume_zero (k : ℕ) : volume k 0 = 0 := by
  induction k with
  | zero => simp [baseV]
  | succ k ih => simp [stepV, prev_zero, ih]

private theorem volume_split (k : ℕ) (a b : Fin (e + 1) → ℕ) :
    volume k (a + prev b) + volume k (b + prev a) = volume (k + 1) (a + b) := by
  simp only [stepV, volume_add baseV stepV, prev_add]
  omega

private theorem volume_bound {k : ℕ} {s : Fin (e + 1) → ℕ} (h : Win k s) : volume k s ≤ 2 ^ k := by
  induction k generalizing s with
  | zero => simpa [baseV, Win] using h
  | succ k ih =>
    obtain ⟨a,b,rfl,hy,hn⟩ := win_split h
    rw [← volume_split baseV stepV, pow_succ]
    have := ih hy
    have := ih hn
    omega

private theorem volume_pennies (k n : ℕ) : volume k (Pi.single (Fin.last e) n) = n := by
  induction k with
  | zero => simp [baseV, Pi.single_apply]
  | succ k ih => simp [stepV, prev_pennies, volume_zero baseV stepV, ih]

/-- Any free transcripts of a winning strategy can be assigned to additional truthful candidates. -/
theorem fill_last_class {k : ℕ} {s : Fin (e + 1) → ℕ} (h : Win k s) (n : ℕ)
    (hcap : volume k s + n ≤ 2 ^ k) : Win k (s + Pi.single (Fin.last e) n) := by
  induction k generalizing s n with
  | zero =>
    change (∑ i, ((s + Pi.single (Fin.last e) n) : Fin (e + 1) → ℕ) i) ≤ 1
    rw [← baseV]
    simpa [volume_add baseV stepV, volume_pennies baseV stepV] using hcap
  | succ k ih =>
    obtain ⟨a,b,rfl,hy,hn⟩ := win_split h
    have byes := volume_bound baseV stepV hy
    have bno := volume_bound baseV stepV hn
    let m := min n (2 ^ k - volume k (a + prev b))
    have hm : m ≤ n := Nat.min_le_left _ _
    have capY : volume k (a + prev b) + m ≤ 2 ^ k := by dsimp [m]; omega
    have capN : volume k (b + prev a) + (n - m) ≤ 2 ^ k := by
      rw [← volume_split baseV stepV, pow_succ] at hcap
      dsimp [m]
      omega
    have y := ih hy m capY
    have z := ih hn (n - m) capN
    have splitP : (Pi.single (Fin.last e) n : Fin (e + 1) → ℕ) =
        Pi.single (Fin.last e) m + Pi.single (Fin.last e) (n - m) := by
      rw [← pennies_add]
      congr 1
      omega
    rw [splitP, add_add_add_comm]
    apply win_parts
    · simpa [prev_add, prev_pennies, add_assoc, add_left_comm, add_comm] using y
    · simpa [prev_add, prev_pennies, add_assoc, add_left_comm, add_comm] using z

end TranscriptVolume

/-- A winning doubled parent supplies enough free transcripts to restore the truthful
    candidates of its even child once the other candidates have a winning strategy. -/
theorem restore_even_pennies {e k n : ℕ} {x s : Fin (e + 1) → ℕ} (hw : Win (k + 1) (x + x))
    (he : x + prev x = s + Pi.single (Fin.last e) n) (hs : Win k s) : Win k (x + prev x) := by
  let V : ℕ → (Fin (e + 1) → ℕ) → ℕ :=
    Nat.rec (motive := fun _ => (Fin (e + 1) → ℕ) → ℕ) (fun t => ∑ i, t i)
      (fun _ f t => f t + f (prev t))
  have baseV (t : Fin (e + 1) → ℕ) : V 0 t = ∑ i, t i := rfl
  have stepV (j : ℕ) (t : Fin (e + 1) → ℕ) : V (j + 1) t = V j t + V j (prev t) := rfl
  have cap := volume_bound baseV stepV hw
  rw [← volume_split baseV stepV, pow_succ] at cap
  have half : V k (x + prev x) ≤ 2 ^ k := by omega
  rw [he] at half ⊢
  rw [volume_add baseV stepV, volume_pennies baseV stepV] at half
  exact fill_last_class baseV stepV hs n half

private theorem refine_split {e : ℕ} {s t u v : Fin (e + 1) → ℕ} (h : s + t = u + v) :
    ∃ a b c d : (Fin (e + 1) → ℕ), s = a + b ∧ t = c + d ∧ u = a + c ∧ v = b + d := by
  let a : (Fin (e + 1) → ℕ) := fun i => min (s i) (u i)
  refine ⟨a, s - a, u - a, t - (u - a), ?_, ?_, ?_, ?_⟩ <;> funext i
  all_goals
    have hi : s i + t i = u i + v i := congrFun h i
    simp only [Pi.add_apply, Pi.sub_apply, a]
    omega

private theorem win_transform_part {e : ℕ} (f : (Fin (e + 1) → ℕ) → (Fin (e + 1) → ℕ))
    (hf : ∀ a b, f (a + b) = f a + f b)
    (hp : ∀ a, f (prev a) = prev (f a))
    (ht : ∀ a, ∑ i, f a i ≤ ∑ i, a i)
    {k : ℕ} {s t : Fin (e + 1) → ℕ} (h : Win k (s + t)) : Win k (s + f t) := by
  induction k generalizing s t with
  | zero =>
    simp only [Win, Pi.add_apply, Finset.sum_add_distrib] at h ⊢
    exact (Nat.add_le_add_left (ht t) _).trans h
  | succ k ih =>
    obtain ⟨u,v,huv,hy,hn⟩ := win_split h
    obtain ⟨a,b,c,d,rfl,rfl,rfl,rfl⟩ := refine_split huv
    rw [hf, add_add_add_comm]
    apply win_parts
    · have h' : Win k ((a + prev b) + (c + prev d)) := by
        simpa only [prev_add, add_add_add_comm a c] using hy
      simpa only [hf, hp, prev_add, add_add_add_comm a (f c)] using ih h'
    · have h' : Win k ((b + prev a) + (d + prev c)) := by
        simpa only [prev_add, add_add_add_comm b d] using hn
      simpa only [hf, hp, prev_add, add_add_add_comm b (f d)] using ih h'

/-- Discarding any subpopulation preserves a winning strategy. -/
theorem discard_part {e k : ℕ} {s t : Fin (e + 1) → ℕ} (h : Win k (s + t)) : Win k s := by
  have h' := win_transform_part (fun _ => 0) (fun _ _ => (zero_add _).symm)
    (fun _ => prev_zero.symm) (fun _ => by simp) h
  simpa using h'

theorem win_mono {e k : ℕ} {s t : Fin (e + 1) → ℕ} (hw : Win k s) (h : t ≤ s) :
    Win k t := by
  have eq : s = t + (s - t) := funext (fun i => (Nat.add_sub_of_le (h i)).symm)
  rw [eq] at hw
  exact discard_part hw

/-- Charging one extra lie to every member of a subpopulation preserves winnability. -/
theorem shift_part {e k : ℕ} {s t : Fin (e + 1) → ℕ} (h : Win k (s + t)) :
    Win k (s + prev t) :=
  win_transform_part prev prev_add (fun _ => rfl) sum_prev_le h

private theorem split_nonempty {e : ℕ} {s : Fin (e + 1) → ℕ} (hs : 2 ≤ ∑ i, s i) :
    ∃ a b : (Fin (e + 1) → ℕ), s = a + b ∧ (∑ i, a i) = 1 ∧ 1 ≤ ∑ i, b i := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < s i := by
    by_contra! h
    have hz : s = 0 := funext (fun i => Nat.eq_zero_of_le_zero (h i))
    simp [hz] at hs
  let a : (Fin (e + 1) → ℕ) := Pi.single i 1
  have ha : a ≤ s := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa [a] using (show 1 ≤ s i by omega)
    · simp [a, Pi.single_eq_of_ne hj]
  have hs' : s = a + (s - a) := funext (fun j => (Nat.add_sub_of_le (ha j)).symm)
  have hsa : (∑ j, a j) = 1 := by simp [a, Pi.single_apply]
  refine ⟨a, s - a, hs', hsa, ?_⟩
  have hsum := congrArg (fun f : (Fin (e + 1) → ℕ) => ∑ j, f j) hs'
  simp only [Pi.add_apply, Finset.sum_add_distrib, hsa] at hsum
  omega

private theorem population_zero {e : ℕ} {s : Fin (e + 1) → ℕ} (h : ∑ i, s i = 0) : s = 0 := by
  funext i
  have hi := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => Nat.zero_le (s j))
    (Finset.mem_univ i)
  exact Nat.eq_zero_of_le_zero (h ▸ hi)

private theorem sum_shift {e : ℕ} (s : Fin (e + 1) → ℕ) :
    (∑ i, prev s i) + s (Fin.last e) = ∑ i, s i := by
  rw [Fin.sum_univ_succ (prev s), Fin.sum_univ_castSucc s]
  have hs (i : Fin e) : prev s i.succ = s i.castSucc := by simp [prev]; rfl
  simp only [show prev s 0 = 0 by rfl, zero_add, hs]

/-- Each surviving candidate has one life plus its remaining lie allowance. -/
private theorem lives_properties (e : ℕ) :
    let L := fun s : (Fin (e + 1) → ℕ) => ∑ i, (e + 1 - i.val) * s i
    (∀ a b, L (a + b) = L a + L b) ∧ (∀ a, L (prev a) + ∑ i, a i = L a) ∧
    (∀ a, ∑ i, a i ≤ L a) := by
  dsimp only
  refine ⟨fun a b => by simp [Nat.mul_add, Finset.sum_add_distrib], ?_, ?_⟩
  · intro a
    rw [Fin.sum_univ_succ (fun i : Fin (e + 1) => (e + 1 - i.val) * prev a i),
      Fin.sum_univ_castSucc a, Fin.sum_univ_castSucc (fun i : Fin (e + 1) => (e + 1 - i.val) * a i)]
    have hs (i : Fin e) : prev a i.succ = a i.castSucc := by simp [prev]; rfl
    simp only [show prev a 0 = 0 by rfl, Nat.mul_zero, zero_add, hs, Fin.val_last,
      Nat.add_sub_cancel_left, one_mul, Fin.val_castSucc, Fin.val_succ]
    rw [← Nat.add_assoc, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← Nat.succ_mul]
    congr 1
    omega
  · intro a
    apply Finset.sum_le_sum
    intro i _
    exact Nat.le_mul_of_pos_left _ (by have := i.isLt; omega)

section Lives

variable {e : ℕ} (L : (Fin (e + 1) → ℕ) → ℕ)
    (addL : ∀ a b, L (a + b) = L a + L b)
    (decL : ∀ a, L (prev a) + ∑ i, a i = L a)
    (popL : ∀ a, ∑ i, a i ≤ L a)

include addL decL

include popL in
private theorem win_by_lives {k : ℕ} {s : Fin (e + 1) → ℕ} (h : L s ≤ k + 1) : Win k s := by
  induction k generalizing s with
  | zero => exact (popL s).trans h
  | succ k ih =>
    by_cases hterm : ∑ i, s i ≤ 1
    · exact Or.inl hterm
    obtain ⟨a,b,rfl,ha,hb⟩ := split_nonempty (s := s) (by omega)
    rw [addL] at h
    have da := decL a
    have db := decL b
    apply win_parts <;> apply ih <;> rw [addL] <;> omega

private theorem small_population_lower {k : ℕ} {s : Fin (e + 1) → ℕ} (hw : Win k s)
    (hmin : 2 ≤ ∑ i, s i) (hmax : ∑ i, s i ≤ 3) : L s ≤ k + 1 := by
  induction k generalizing s with
  | zero => change ∑ i, s i ≤ 1 at hw; omega
  | succ k ih =>
    obtain ⟨a,b,rfl,hy,hn⟩ := win_split hw
    simp only [Pi.add_apply, Finset.sum_add_distrib] at hmin hmax
    rw [addL]
    have da := decL a
    have db := decL b
    have pa := sum_shift a
    have pb := sum_shift b
    have yes (small : ∑ i, b i ≤ 1) (live : 2 ≤ (∑ i, a i) + ∑ i, prev b i) :
        L a + L b ≤ k + 1 + 1 := by
      have hh := ih hy (by simpa [Finset.sum_add_distrib] using live)
        (by simp only [Pi.add_apply, Finset.sum_add_distrib]; omega)
      rw [addL] at hh
      omega
    have no (small : ∑ i, a i ≤ 1) (live : 2 ≤ (∑ i, b i) + ∑ i, prev a i) :
        L a + L b ≤ k + 1 + 1 := by
      have hh := ih hn (by simpa [Finset.sum_add_distrib] using live)
        (by simp only [Pi.add_apply, Finset.sum_add_distrib]; omega)
      rw [addL] at hh
      omega
    by_cases hyes : (∑ i, b i ≤ 1) ∧ 2 ≤ (∑ i, a i) + ∑ i, prev b i
    · exact yes hyes.1 hyes.2
    by_cases hno : (∑ i, a i ≤ 1) ∧ 2 ≤ (∑ i, b i) + ∑ i, prev a i
    · exact no hno.1 hno.2
    have za : (∑ i, prev a i) = 0 := by omega
    have zb : (∑ i, prev b i) = 0 := by omega
    have lzero : L 0 = 0 := by have := addL 0 0; simp only [zero_add] at this; omega
    rw [population_zero za, lzero] at da
    rw [population_zero zb, lzero] at db
    omega

include popL in
private theorem win_four {k : ℕ} (a b c d : Fin (e + 1) → ℕ)
    (pa : ∑ i, a i ≤ 1) (pb : ∑ i, b i ≤ 1) (pc : ∑ i, c i ≤ 1) (pd : ∑ i, d i ≤ 1)
    (abc : L a + L b + L c ≤ k + 1) (abd : L a + L b + L d ≤ k + 1)
    (acd : L a + L c + L d ≤ k + 1) (bcd : L b + L c + L d ≤ k + 1) :
    Win k ((a + b) + (c + d)) := by
  have lzero : L 0 = 0 := by have := addL 0 0; simp only [zero_add] at this; omega
  induction k generalizing a b c d with
  | zero =>
    have ha := popL a
    have hb := popL b
    have hc := popL c
    have hd := popL d
    simp only [Win, Pi.add_apply, Finset.sum_add_distrib]
    omega
  | succ k ih =>
    by_cases ha : (∑ i, a i) = 0
    · rw [population_zero ha] at *
      apply win_by_lives L addL decL popL
      simpa [addL, lzero, Nat.add_assoc] using bcd
    by_cases hb : (∑ i, b i) = 0
    · rw [population_zero hb] at *
      apply win_by_lives L addL decL popL
      simpa [addL, lzero, Nat.add_assoc] using acd
    by_cases hc : (∑ i, c i) = 0
    · rw [population_zero hc] at *
      apply win_by_lives L addL decL popL
      simpa [addL, lzero, Nat.add_assoc] using abd
    by_cases hd : (∑ i, d i) = 0
    · rw [population_zero hd] at *
      apply win_by_lives L addL decL popL
      simpa [addL, lzero, Nat.add_assoc] using abc
    have da := decL a
    have db := decL b
    have dc := decL c
    have dd := decL d
    apply win_parts <;> rw [prev_add]
    · exact ih a b (prev c) (prev d) pa pb ((sum_prev_le c).trans pc) ((sum_prev_le d).trans pd)
        (by omega) (by omega) (by omega) (by omega)
    · exact ih c d (prev a) (prev b) pc pd ((sum_prev_le a).trans pa) ((sum_prev_le b).trans pb)
        (by omega) (by omega) (by omega) (by omega)

end Lives

private theorem upper_from_triples {e k : ℕ} {s : Fin (e + 1) → ℕ} (hs : (∑ i, s i) ≤ 4)
    (h : ∀ t ≤ s, 2 ≤ (∑ i, t i) → (∑ i, t i) ≤ 3 → (∑ i, (e + 1 - i.val) * t i) ≤ k + 1) :
    Win k s := by
  let L := fun t : (Fin (e + 1) → ℕ) => ∑ i, (e + 1 - i.val) * t i
  obtain ⟨addL,decL,popL⟩ := lives_properties e
  change (∀ a b, L (a + b) = L a + L b) at addL
  change ∀ t ≤ s, 2 ≤ (∑ i, t i) → (∑ i, t i) ≤ 3 → L t ≤ k + 1 at h
  by_cases term : ∑ i, s i ≤ 1
  · exact terminal_win k term
  by_cases three : ∑ i, s i ≤ 3
  · exact win_by_lives L addL decL popL (h s le_rfl (by omega) three)
  obtain ⟨a,u,rfl,ha,_⟩ := split_nonempty (s := s) (by omega)
  simp only [Pi.add_apply, Finset.sum_add_distrib, ha] at hs three
  obtain ⟨b,v,rfl,hb,_⟩ := split_nonempty (s := u) (by omega)
  simp only [Pi.add_apply, Finset.sum_add_distrib, hb] at hs three
  obtain ⟨c,d,rfl,hc,_⟩ := split_nonempty (s := v) (by omega)
  simp only [Pi.add_apply, Finset.sum_add_distrib, hc] at hs three
  have hd : ∑ i, d i = 1 := by omega
  rw [← add_assoc a b]
  apply win_four L addL decL popL a b c d ha.le hb.le hc.le hd.le
  all_goals
    rw [← addL, ← addL]
    apply h
    · intro i
      simp only [Pi.add_apply]
      omega
    · simp [Finset.sum_add_distrib, ha, hb, hc, hd]
    · simp [Finset.sum_add_distrib, ha, hb, hc, hd]

/-- For at most four candidates, the total lives of every pair and triple determine
    the exact winning horizon. Each live candidate has one life plus its remaining lies. -/
theorem win_iff_triple_lives {e k : ℕ} {s : Fin (e + 1) → ℕ} (hs : (∑ i, s i) ≤ 4) :
    Win k s ↔ ∀ t ≤ s, 2 ≤ (∑ i, t i) → (∑ i, t i) ≤ 3 →
      (∑ i, (e + 1 - i.val) * t i) ≤ k + 1 := by
  refine ⟨?_, upper_from_triples hs⟩
  intro hw t ht lo hi
  obtain ⟨addL,decL,_⟩ := lives_properties e
  exact small_population_lower (fun v : Fin (e + 1) → ℕ => ∑ i, (e + 1 - i.val) * v i)
    addL decL (win_mono hw ht) lo hi

private theorem lift_shift {e : ℕ} {t x : Fin (e + 1) → ℕ} (h : t ≤ prev x) :
    ∃ b : (Fin (e + 1) → ℕ), b ≤ x ∧ prev b = t ∧ (∑ i, b i) = ∑ i, t i := by
  let b : (Fin (e + 1) → ℕ) := Fin.lastCases 0 (fun i : Fin e => t i.succ)
  have ps (s : Fin (e + 1) → ℕ) (i : Fin e) : prev s i.succ = s i.castSucc := by simp [prev]; rfl
  have hb : b ≤ x := by
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [b]
    · simpa [b, ps] using h i.succ
  have heq : prev b = t := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact (Nat.eq_zero_of_le_zero (h 0)).symm
    · simp [ps, b]
  refine ⟨b, hb, heq, ?_⟩
  have hp := sum_shift b
  simpa [heq, b] using hp.symm

private theorem split_substate {e : ℕ} {t x z : Fin (e + 1) → ℕ} (h : t ≤ x + z) :
    ∃ a b : (Fin (e + 1) → ℕ), t = a + b ∧ a ≤ x ∧ b ≤ z := by
  let a : (Fin (e + 1) → ℕ) := fun i => min (t i) (x i)
  refine ⟨a, t - a, funext (fun i => (Nat.add_sub_of_le (Nat.min_le_left _ _)).symm),
    fun i => Nat.min_le_right _ _, ?_⟩
  intro i
  have hi : t i ≤ x i + z i := h i
  change t i - min (t i) (x i) ≤ z i
  omega

/-- A pair or triple duplicated in the parent already satisfies its lives bound with one
    fewer question. Replacing a lower-life copy by a higher-life twin proves the bound
    for mixed classes. In a single class, one answer keeps half its candidates in place. -/
private theorem kept_lower {e k : ℕ} {t : Fin (e + 1) → ℕ} (hw : Win (k + 1) (t + t))
    (ht : 2 ≤ ∑ i, t i) (ht' : ∑ i, t i ≤ 3) : (∑ i, (e + 1 - i.val) * t i) ≤ k + 1 := by
  let L := fun s : (Fin (e + 1) → ℕ) => ∑ i, (e + 1 - i.val) * s i
  obtain ⟨addL,decL,_⟩ := lives_properties e
  change (∀ a b, L (a + b) = L a + L b) at addL
  change L t ≤ k + 1
  by_cases distinct : ∃ i j, 0 < t i ∧ 0 < t j ∧ i.val < j.val
  · obtain ⟨i,j,hi,hj,hij⟩ := distinct
    let one := fun i : Fin (e + 1) => (Pi.single i 1 : Fin (e + 1) → ℕ)
    have contained (a : Fin (e + 1)) (ha : 0 < t a) : one a ≤ t := by
      intro b
      by_cases hab : b = a
      · simpa [one, hab] using (show 1 ≤ t a by omega)
      · simp [one, Pi.single_eq_of_ne hab]
    have eq : t = (t - one j) + one j := funext (fun m => (Nat.sub_add_cancel (contained j hj m)).symm)
    have alt : Win (k + 1) ((t - one j) + one i) :=
      win_mono hw (add_le_add (tsub_le_self) (contained i hi))
    have count (a : Fin (e + 1)) : ∑ m, one a m = 1 := by simp [one, Pi.single_apply]
    have hct := congrArg (fun u : (Fin (e + 1) → ℕ) => ∑ m, u m) eq
    simp only [Pi.add_apply, Finset.sum_add_distrib, count] at hct
    have bound := small_population_lower L addL decL alt
      (by simp only [Pi.add_apply, Finset.sum_add_distrib, count]; omega)
      (by simp only [Pi.add_apply, Finset.sum_add_distrib, count]; omega)
    have lOne (a : Fin (e + 1)) : L (one a) = e + 1 - a.val := by
      simp [L, one, Pi.single_apply, Finset.sum_ite_eq', mul_ite]
    have he := congrArg L eq
    rw [addL, lOne] at he bound
    have := j.isLt
    omega
  · obtain ⟨i,hi⟩ : ∃ i, 0 < t i := by
      by_contra! h
      have hz : t = 0 := funext (fun i => Nat.eq_zero_of_le_zero (h i))
      simp [hz] at ht
    have outside (j : Fin (e + 1)) (hj : j ≠ i) : t j = 0 := by
      by_contra! h
      have hne : j.val ≠ i.val := fun he => hj (Fin.ext he)
      rcases lt_or_gt_of_ne hne with hl | hl
      · exact distinct ⟨j,i,by omega,hi,hl⟩
      · exact distinct ⟨i,j,hi,by omega,hl⟩
    obtain ⟨a,b,hs,hy,hn⟩ := win_split hw
    have cover (u v : Fin (e + 1) → ℕ) (hh : t i ≤ u i) : t ≤ u + v := by
      intro j
      by_cases he : j = i
      · subst j
        exact hh.trans (Nat.le_add_right _ _)
      · rw [outside j he]
        exact Nat.zero_le _
    have he : t i + t i = a i + b i := congrFun hs i
    by_cases ha : t i ≤ a i
    · exact small_population_lower L addL decL (win_mono hy (cover a _ ha)) ht ht'
    · exact small_population_lower L addL decL (win_mono hn (cover b _ (by omega))) ht ht'

/-- Every two- or three-candidate subpopulation in the even child meets its sharp lives bound. -/
private theorem even_triple_bound {e k : ℕ} {x t : Fin (e + 1) → ℕ} (hw : Win (k + 1) (x + x))
    (ht : t ≤ x + prev x) (lo : 2 ≤ ∑ i, t i) (hi : ∑ i, t i ≤ 3) :
    (∑ i, (e + 1 - i.val) * t i) ≤ k + 1 := by
  let L := fun s : (Fin (e + 1) → ℕ) => ∑ i, (e + 1 - i.val) * s i
  obtain ⟨addL,decL,_⟩ := lives_properties e
  change (∀ a b, L (a + b) = L a + L b) at addL
  change (∀ a, L (prev a) + ∑ i, a i = L a) at decL
  obtain ⟨a,v,rfl,ha,hv⟩ := split_substate ht
  obtain ⟨b,hb,rfl,pb⟩ := lift_shift hv
  by_cases empty : (∑ i, b i) = 0
  · have he : a + prev b = a := by rw [population_zero empty, prev_zero, add_zero]
    rw [he] at lo hi ⊢
    exact kept_lower (win_mono hw (add_le_add ha ha)) lo hi
  · have possible := win_mono hw (add_le_add ha hb)
    have same : (∑ i, (a + b) i) = ∑ i, (a + prev b) i := by simp [Finset.sum_add_distrib, pb]
    have bound := small_population_lower L addL decL possible (same.symm ▸ lo) (same.symm ▸ hi)
    have drop := decL b
    change L (a + prev b) ≤ k + 1
    rw [addL] at bound ⊢
    omega

/-- Every subpopulation of at most four candidates in the even child can be identified
    within the original horizon, regardless of the number of candidates in the parent. -/
theorem even_four_subpopulation {e k : ℕ} {x s : Fin (e + 1) → ℕ}
    (hw : Win (k + 1) (x + x)) (hle : s ≤ x + prev x) (hs : (∑ i, s i) ≤ 4) : Win k s :=
  (win_iff_triple_lives hs).2 (fun _ h lo hi => even_triple_bound hw (h.trans hle) lo hi)

/-- If at most four candidates in the even child can still lie, even splitting is optimal
    with any number of additional candidates who must answer truthfully. -/
theorem even_at_most_four_can_lie {e k : ℕ} {x : Fin (e + 1) → ℕ}
    (hw : Win (k + 1) (x + x)) (hs : (∑ i, Function.update (x + prev x) (Fin.last e) 0 i) ≤ 4) :
    Win k (x + prev x) := by
  apply restore_even_pennies hw (erase_decomp (x + prev x))
  apply even_four_subpopulation hw _ hs
  intro i
  by_cases hi : i = Fin.last e <;> simp [Function.update, hi]

private theorem one_sided {e k : ℕ} {x a b : Fin (e + 1) → ℕ} (hs : x + x = a + b) (ha : x ≤ a)
    (hy : Win k (a + prev b)) : Win k (x + prev x) := by
  let d := a - x
  have had : a = x + d := funext (fun i => (Nat.add_sub_of_le (ha i)).symm)
  have hbd : x = b + d := by
    funext i
    have he : x i + x i = a i + b i := congrFun hs i
    have hi : x i ≤ a i := ha i
    change x i = b i + (a i - x i)
    omega
  have h : Win k ((x + prev b) + d) := by simpa only [had, add_right_comm x d] using hy
  have hh := shift_part h
  rw [add_assoc, ← prev_add, ← hbd] at hh
  exact hh

/-- Two occupied lie classes remain after deleting the truthful candidates. -/
def H1 : Prop :=
  ∀ (e k : ℕ) (x q : Fin (e + 1) → ℕ), x (Fin.last e) = 0 →
    5 ≤ ∑ i, Function.update (x + prev x) (Fin.last e) 0 i →
    (Finset.univ.filter (fun i => 0 < x i)).card = 2 →
    k + 1 < ∑ i, (e + 1 - i.val) * Function.update (x + prev x) (Fin.last e) 0 i →
    q ≤ (fun i => 2 * x i) → (∃ i, q i < x i) → (∃ j, x j < q j) →
    Win k (yesState (fun i => 2 * x i) q) → Win k (noState (fun i => 2 * x i) q) →
    Win k (Function.update (x + prev x) (Fin.last e) 0)

/-- At least three occupied lie classes remain after deleting the truthful candidates. -/
def H2 : Prop :=
  ∀ (e k : ℕ) (x q : Fin (e + 1) → ℕ), x (Fin.last e) = 0 →
    5 ≤ ∑ i, Function.update (x + prev x) (Fin.last e) 0 i →
    3 ≤ (Finset.univ.filter (fun i => 0 < x i)).card →
    k + 1 < ∑ i, (e + 1 - i.val) * Function.update (x + prev x) (Fin.last e) 0 i →
    q ≤ (fun i => 2 * x i) → (∃ i, q i < x i) → (∃ j, x j < q j) →
    Win k (yesState (fun i => 2 * x i) q) → Win k (noState (fun i => 2 * x i) q) →
    Win k (Function.update (x + prev x) (Fin.last e) 0)

/-- The remaining two cases suffice for every doubled parent whose last class is empty. -/
theorem even_without_last (two : H1) (many : H2) {e k : ℕ} {x : Fin (e + 1) → ℕ}
    (hx : x (Fin.last e) = 0) (hw : Win (k + 1) (x + x)) : Win k (x + prev x) := by
  obtain ⟨a,b,hs,hy,hn⟩ := win_split hw
  by_cases high : x ≤ a
  · exact one_sided hs high hy
  by_cases low : a ≤ x
  · apply one_sided (a := b) (b := a) (hs.trans (add_comm _ _)) _ hn
    intro i
    have he : x i + x i = a i + b i := congrFun hs i
    have hi : a i ≤ x i := low i
    change x i ≤ b i
    omega
  obtain ⟨i,hi⟩ : ∃ i, a i < x i := by by_contra! h; exact high h
  obtain ⟨j,hj⟩ : ∃ j, x j < a j := by by_contra! h; exact low h
  have hej : x j + x j = a j + b j := congrFun hs j
  have hij : i ≠ j := by rintro rfl; omega
  have xi : 0 < x i := by omega
  have xj : 0 < x j := by omega
  have active : 1 < (Finset.univ.filter (fun t => 0 < x t)).card :=
    Finset.one_lt_card_iff.mpr ⟨i, j, by simp [xi], by simp [xj], hij⟩
  by_cases few : (∑ t, Function.update (x + prev x) (Fin.last e) 0 t) ≤ 4
  · exact even_at_most_four_can_lie hw few
  apply restore_even_pennies hw (erase_decomp (x + prev x))
  let L := fun s : (Fin (e + 1) → ℕ) => ∑ i, (e + 1 - i.val) * s i
  obtain ⟨addL,decL,popL⟩ := lives_properties e
  by_cases short : L (Function.update (x + prev x) (Fin.last e) 0) ≤ k + 1
  · exact win_by_lives L addL decL popL short
  have dbl : (fun i => 2 * x i) = x + x := funext (fun i => two_mul _)
  have ha : a ≤ (fun i => 2 * x i) := by
    rw [dbl, hs]
    exact fun i => Nat.le_add_right _ _
  have ya : Win k (yesState (fun i => 2 * x i) a) := by rwa [dbl, hs, yes_parts]
  have na : Win k (noState (fun i => 2 * x i) a) := by rwa [dbl, hs, no_parts]
  by_cases pair : (Finset.univ.filter (fun t => 0 < x t)).card = 2
  · exact two e k x a hx (by omega) pair (lt_of_not_ge short) ha ⟨i,hi⟩ ⟨j,hj⟩ ya na
  · exact many e k x a hx (by omega) (by omega) (lt_of_not_ge short) ha ⟨i,hi⟩ ⟨j,hj⟩ ya na

theorem main : H1 → H2 → type_of% @OMA.S_mo_165093.main := by
  intro two many e x k hq
  have dbl : (fun i => 2 * x i) = x + x := funext (fun i => two_mul _)
  rw [dbl] at hq ⊢
  have hw : Win (k + 1) (x + x) := Or.inr hq
  rw [yes_parts, no_parts, and_self]
  let z := Function.update x (Fin.last e) 0
  let p : Fin (e + 1) → ℕ := Pi.single (Fin.last e) (x (Fin.last e))
  have hxp : x = z + p := erase_decomp x
  have trimmed : Win (k + 1) (z + z) := by
    apply discard_part (t := p + p)
    rwa [hxp, add_add_add_comm] at hw
  have hy := even_without_last two many (x := z) (by simp [z]) trimmed
  have target : x + prev x = (z + prev z) + p := by
    calc
      x + prev x = (z + p) + prev (z + p) := congrArg (fun t => t + prev t) hxp
      _ = (z + prev z) + p := by simp [p, prev_add, prev_pennies, add_right_comm]
  exact restore_even_pennies hw target hy

end OMA.R_mo_165093_R1
