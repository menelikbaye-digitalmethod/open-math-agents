import OMAStatements.S_oeis_a347793

/-!
# Reflection centers of the cubic Beatty intersection A347793

The prefix count walk G(N) counts common terms in [1,N] twice and subtracts N.
Every finite prefix repeats at an odd shift. A bounded integer walk attains both
extrema. Repeating a prefix containing both would force its translated starting
height to be zero, while a walk of odd length has odd height. This proves
unbounded absolute discrepancy without hypotheses.

If the last L letters before K are the reverse of the first L, then
G(K-n) = G(K)-G(n) for n ≤ L. H1 and H2 ask for arbitrarily long such matches
with terminal height bounded above and below, respectively. These can be different
sequences of centers. A one-sided global bound then reflects to a bound on the
other side. Transferring to the increasing enumeration yields the OEIS conjecture,
and in fact every integer error is attained infinitely often.

The finite tests use integer cube roots. For D=2,4 the largest k satisfying
D*k³ < (m+1)³ is floor(cuberoot(floor(((m+1)³-1)/D))).
Source: https://oeis.org/A347793. Statement contributed by @Interne52105110.
-- Credit: @liquidk
-/
namespace OMA.R_oeis_a347793_R1
open OMA.S_oeis_a347793


theorem cubic_parameters :
    ∃ α β : ℝ, α⁻¹ = (2:ℝ) ^ ((1:ℝ)/3) ∧ β⁻¹ = (2:ℝ) ^ ((2:ℝ)/3) ∧
      Irrational α ∧ Irrational β ∧ α^2 = β ∧ 2*α*β=1 ∧
      3/4 < α ∧ α < 4/5 ∧ 3/5 < β ∧ β < 2/3 := by
  let r : ℝ := (2:ℝ) ^ ((1:ℝ)/3)
  have rp : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have cube : r^3=2 := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
    norm_num
  have sqr : r^2 = (2:ℝ) ^ ((2:ℝ)/3) := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
    congr 1
    norm_num
  have fourth : (r^2)^3 = 4 := by rw [← pow_mul, Nat.mul_comm 2 3, pow_mul, cube]; norm_num
  have irr {x : ℝ} {m : ℤ} (xp : 0 ≤ x) (cub : x^3 = (m:ℝ))
      (one : (1:ℝ) < m) (eight : (m:ℝ) < 8) : Irrational x := by
    apply irrational_nrt_of_notint_nrt 3 m cub _ (by decide)
    have lo : 1 < x := lt_of_pow_lt_pow_left₀ 3 xp (by rw [cub]; norm_num; exact one)
    have hi : x < 2 := lt_of_pow_lt_pow_left₀ 3 (by norm_num) (by rw [cub]; norm_num; exact eight)
    rintro ⟨k,rfl⟩
    have l : (1:ℤ)<k := by exact_mod_cast lo
    have u : k<(2:ℤ) := by exact_mod_cast hi
    omega
  have ri : Irrational r := irr (m:=2) rp.le (by simpa using cube) (by norm_num) (by norm_num)
  have si : Irrational (r^2) := irr (m:=4) (sq_nonneg _) (by simpa using fourth) (by norm_num) (by norm_num)
  let α := r⁻¹
  let β := (r^2)⁻¹
  have ap : 0 < α := inv_pos.mpr rp
  have bp : 0 < β := inv_pos.mpr (pow_pos rp _)
  have ac : α^3 = 1/2 := by simp only [α,inv_pow,cube]; norm_num
  have bc : β^3 = 1/4 := by simp only [β,inv_pow,fourth]; norm_num
  refine ⟨α,β,by simp [α,r],by simpa [β] using sqr,ri.inv,si.inv,?_,?_,?_,?_,?_,?_⟩
  · simp [α,β]
  · dsimp [α,β]
    field_simp [rp.ne']
    nlinarith [cube]
  · exact lt_of_pow_lt_pow_left₀ 3 ap.le (by rw [ac]; norm_num)
  · exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) (by rw [ac]; norm_num)
  · exact lt_of_pow_lt_pow_left₀ 3 bp.le (by rw [bc]; norm_num)
  · exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) (by rw [bc]; norm_num)

theorem odd_returns_above (α β : ℝ) (hs : α^2=β) (hp : 2*α*β=1)
    (ha : 3/4 < α) (hA : α < 4/5) (hb : 3/5 < β) (hB : β < 2/3)
    (ε : ℝ) (he : 0<ε) (L : ℕ) : ∃ q : ℕ, L ≤ q ∧ 0<q ∧ Odd q ∧
    ∃ b c : ℤ, |(q:ℝ)*α-b| < ε ∧ |(q:ℝ)*β-c| < ε := by
  let step (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
    (s.1 + 2*s.2.1 + 2*s.2.2, s.1 + s.2.1 + 2*s.2.2, s.1 + s.2.1 + s.2.2)
  let orbit (n : ℕ) := step^[n] (1,0,0)
  have orbit_succ (n : ℕ) : orbit (n+1) = step (orbit n) := Function.iterate_succ_apply' .. 
  have grows (n : ℕ) : 1 ≤ (orbit n).1 ∧ n ≤ (orbit n).1 ∧
      n ≤ (orbit n).2.1 ∧ Odd (orbit n).1 := by
    induction n with
    | zero => norm_num [orbit, Odd]
    | succ n ih =>
      obtain ⟨hp,ha,hb,ho⟩ := ih
      obtain ⟨x,hx⟩ := ho
      refine ⟨?_,?_,?_,x+(orbit n).2.1+(orbit n).2.2,?_⟩ <;> simp only [orbit_succ, step] <;> omega

  let E (α : ℝ) (s : (ℕ × ℕ × ℕ)) := s.1*α-s.2.1
  let F (β : ℝ) (s : (ℕ × ℕ × ℕ)) := s.1*β-s.2.2

  have e_step {α β : ℝ} (hs : α^2=β) (hp : 2*α*β=1) (s : (ℕ × ℕ × ℕ)) :
      E α (step s) = (1-2*α)*E α s + (2-2*α)*F β s := by
    dsimp [E,F,step]
    push_cast
    linear_combination 2*(s.1:ℝ)*hs + (s.1:ℝ)*hp

  have f_step {α β : ℝ} (hs : α^2=β) (hp : 2*α*β=1) (s : (ℕ × ℕ × ℕ)) :
      F β (step s) = (1-2*β)*(E α s + F β s) := by
    have hq : 2*β^2 = α := calc
      _ = (2*α*β)*α := by rw [←hs]; ring
      _ = _ := by rw [hp]; simp
    dsimp [E,F,step]
    push_cast
    linear_combination (s.1:ℝ)*hp + (s.1:ℝ)*hq

  /- The first row has absolute coefficient sum one, and the second row contracts
  by a factor of at most two thirds. This forces a strict contraction every two steps. -/
  have two_steps {α β : ℝ} (hs : α^2=β) (hp : 2*α*β=1)
      (ha : 3/4 < α) (hA : α < 4/5) (hb : 3/5 < β) (hB : β < 2/3)
      (s : (ℕ × ℕ × ℕ)) {t : ℝ} (hE : |E α s| ≤ t) (hF : |F β s| ≤ t) :
      |E α (step (step s))| ≤ (14/15)*t ∧ |F β (step (step s))| ≤ (14/15)*t := by
    have t0 := (abs_nonneg _).trans hE
    have e (v : (ℕ × ℕ × ℕ)) (K L : ℝ) (he : |E α v| ≤ K) (hf : |F β v| ≤ L) :
        |E α (step v)| ≤ (2*α-1)*K + (2-2*α)*L := by
      rw [e_step hs hp]
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_mul,abs_of_nonpos (show 1-2*α ≤ 0 by linarith),abs_of_nonneg (show 0 ≤ 2-2*α by linarith)]
      rw [neg_sub]
      exact add_le_add (mul_le_mul_of_nonneg_left he (by linarith)) (mul_le_mul_of_nonneg_left hf (by linarith))
    have f (v : (ℕ × ℕ × ℕ)) {K : ℝ} (he : |E α v| ≤ K) (hf : |F β v| ≤ K) :
        |F β (step v)| ≤ (2/3)*K := by
      rw [f_step hs hp,abs_mul,abs_of_nonpos (show 1-2*β ≤ 0 by linarith),neg_sub]
      calc
        _ ≤ (2*β-1)*(K+K) := mul_le_mul_of_nonneg_left ((abs_add_le ..).trans (add_le_add he hf)) (by linarith)
        _ ≤ (1/3)*(K+K) := mul_le_mul_of_nonneg_right (by linarith) (by have := (abs_nonneg _).trans he; linarith)
        _ = _ := by ring
    have e1 : |E α (step s)| ≤ t := (e s t t hE hF).trans_eq (by ring)
    have f1 := f s hE hF
    constructor
    · apply (e (step s) t ((2/3)*t) e1 f1).trans
      calc (2*α-1)*t+(2-2*α)*((2/3)*t) = ((2*α+1)/3)*t := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) t0
    · have ub : (2/3 : ℝ)*t ≤ t := by linarith
      exact (f (step s) e1 (f1.trans ub)).trans (by linarith)
  have bound (k : ℕ) : |E α (orbit (2*k))| ≤ (14/15 : ℝ)^k ∧ |F β (orbit (2*k))| ≤ (14/15 : ℝ)^k := by
    induction k with
    | zero =>
      constructor <;> simp [E,F,orbit,abs_of_pos (show 0<α by linarith),abs_of_pos (show 0<β by linarith)] <;> linarith
    | succ k ih =>
      have stepbound := two_steps hs hp ha hA hb hB _ ih.1 ih.2
      simpa only [show 2*(k+1)=(2*k+1)+1 by omega,orbit_succ,pow_succ',Nat.succ_eq_add_one] using stepbound
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one he (show (14/15 : ℝ)<1 by norm_num)
  have tail : (14/15 : ℝ)^(k+L) < ε := by
    rw [pow_add]
    apply lt_of_le_of_lt _ hk
    apply mul_le_of_le_one_right (by positivity)
    exact pow_le_one₀ (by norm_num) (by norm_num)
  let n := 2*(k+L)
  obtain ⟨p,gn,_,ho⟩ := grows n
  have b := bound (k+L)
  exact ⟨(orbit n).1, (show L ≤ n by dsimp [n]; omega).trans gn, p, ho,
    (orbit n).2.1,(orbit n).2.2,b.1.trans_lt tail,b.2.trans_lt tail⟩

/-- A positive integer belongs to the Beatty set of inverse slope iff the floor advances. -/
theorem inBeatty_iff_jump {α : ℝ} (ha : 0 < α) (ia : Irrational α)
    {m : ℕ} (hm : 0 < m) :
    InBeatty α⁻¹ m ↔ ⌊(m : ℝ) * α⌋ < ⌊((m + 1 : ℕ) : ℝ) * α⌋ := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨lo, hi⟩ := (Nat.floor_eq_iff (by positivity)).mp hk.symm
    rw [le_mul_inv_iff₀ ha] at lo
    rw [mul_inv_lt_iff₀ ha] at hi
    have hne := (ia.natCast_mul hm.ne').ne_int (k : ℤ)
    push_cast at hne
    have hl : ⌊(m : ℝ) * α⌋ < (k : ℤ) := Int.floor_lt.mpr (by exact_mod_cast lt_of_le_of_ne lo hne)
    have hu : (k : ℤ) ≤ ⌊((m + 1 : ℕ) : ℝ) * α⌋ := Int.le_floor.mpr (by push_cast; exact hi.le)
    exact hl.trans_le hu
  · intro hj
    let K : ℤ := ⌊((m + 1 : ℕ) : ℝ) * α⌋
    have hK : 0 ≤ K := Int.floor_nonneg.mpr (by positivity)
    have castK : (K.toNat : ℝ) = (K : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hK
    refine ⟨K.toNat, ((Nat.floor_eq_iff (by positivity)).mpr ?_).symm⟩
    rw [le_mul_inv_iff₀ ha, mul_inv_lt_iff₀ ha, castK]
    refine ⟨(Int.floor_lt.mp hj).le, ?_⟩
    have hi : (K : ℝ) < ((m + 1 : ℕ) : ℝ) * α :=
      lt_of_le_of_ne (Int.floor_le _) ((ia.natCast_mul (Nat.succ_ne_zero m)).ne_int K).symm
    simpa using hi

private theorem floor_window {α : ℝ} (ia : Irrational α) (N : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (q : ℕ) (u : ℤ), |(q : ℝ) * α - u| < ε →
      ∀ m : ℕ, 0 < m → m ≤ N → ⌊((m + q : ℕ) : ℝ) * α⌋ = ⌊(m : ℝ) * α⌋ + u := by
  induction N with
  | zero => exact ⟨1, by norm_num, by intros; omega⟩
  | succ N ih =>
    obtain ⟨ε, hε, old⟩ := ih
    let x := ((N + 1 : ℕ) : ℝ) * α
    have hx : Irrational x := ia.natCast_mul (Nat.succ_ne_zero N)
    have hl : (⌊x⌋ : ℝ) < x := (Int.floor_le x).lt_of_ne (hx.ne_int _).symm
    have hu := Int.lt_floor_add_one x
    refine ⟨min ε (min (x - ⌊x⌋) (⌊x⌋ + 1 - x)), lt_min hε (lt_min (by linarith) (by linarith)), ?_⟩
    intro q u hq m hm hN
    obtain ⟨hqε, hleft, hright⟩ := lt_min_iff.mp hq |>.imp_right lt_min_iff.mp
    rcases eq_or_lt_of_le hN with rfl | hsmall
    · apply Int.floor_eq_iff.mpr
      change ((⌊x⌋ + u : ℤ) : ℝ) ≤ ↑(N + 1 + q) * α ∧ ↑(N + 1 + q) * α < ↑(⌊x⌋ + u : ℤ) + 1
      rw [Nat.cast_add, add_mul, Int.cast_add]
      change ↑⌊x⌋ + ↑u ≤ x + ↑q * α ∧ x + ↑q * α < ↑⌊x⌋ + ↑u + 1
      obtain ⟨hlo, _⟩ := abs_lt.mp hleft
      obtain ⟨_, hhi⟩ := abs_lt.mp hright
      constructor <;> linarith
    · exact old q u hqε m hm (by omega)

private theorem transfer_one {α : ℝ} (ha : 0 < α) (ia : Irrational α) (N : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (q : ℕ) (u : ℤ), |(q : ℝ) * α - u| < ε →
      ∀ m : ℕ, 0 < m → m ≤ N → (InBeatty α⁻¹ (m + q) ↔ InBeatty α⁻¹ m) := by
  obtain ⟨ε, hp, shift⟩ := floor_window ia (N + 1)
  refine ⟨ε, hp, ?_⟩
  intro q u hq m hm hN
  rw [inBeatty_iff_jump ha ia (by omega : 0 < m + q), inBeatty_iff_jump ha ia hm,
    show m + q + 1 = m + 1 + q by omega,
    shift q u hq m hm (by omega), shift q u hq (m + 1) (by omega) (by omega)]
  omega

theorem transfer {α β : ℝ} (ha : 0 < α) (hb : 0 < β) (ia : Irrational α) (ib : Irrational β)
    (N : ℕ) : ∃ ε : ℝ, 0 < ε ∧ ∀ (q : ℕ) (u v : ℤ),
      |(q : ℝ) * α - u| < ε → |(q : ℝ) * β - v| < ε →
      ∀ m : ℕ, 0 < m → m ≤ N →
        ((InBeatty α⁻¹ (m + q) ∧ InBeatty β⁻¹ (m + q)) ↔
         (InBeatty α⁻¹ m ∧ InBeatty β⁻¹ m)) := by
  obtain ⟨S, hS, sa⟩ := transfer_one ha ia N
  obtain ⟨T, hT, sb⟩ := transfer_one hb ib N
  refine ⟨min S T, lt_min hS hT, ?_⟩
  intro q u v hq hr m hm hN
  exact and_congr (sa q u (lt_min_iff.mp hq).1 m hm hN) (sb q v (lt_min_iff.mp hr).2 m hm hN)

theorem inBeatty_cubes {r : ℝ} {D : ℕ} (hr : 1 ≤ r) (hc : r ^ 3 = D) (m : ℕ) :
    InBeatty r m ↔ ∃ k ≤ m, m ^ 3 ≤ D * k ^ 3 ∧ D * k ^ 3 < (m + 1) ^ 3 := by
  have hr0 : 0 ≤ r := by linarith
  have hpow (k : ℕ) : ((k : ℝ) * r) ^ 3 = ↑(D * k ^ 3) := by
    rw [mul_pow, hc]; push_cast; ring
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨lo, hi⟩ := (Nat.floor_eq_iff (by positivity)).mp hk.symm
    have kh : (k : ℝ) ≤ (k : ℝ) * r := le_mul_of_one_le_right (by positivity) hr
    have b : (k : ℝ) < (m + 1 : ℕ) := by push_cast; linarith
    have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ (m : ℝ)) lo 3
    have h₂ := pow_lt_pow_left₀ hi (by positivity) (by decide : 3 ≠ 0)
    rw [hpow] at h₁ h₂
    exact ⟨k, Nat.le_of_lt_succ (by exact_mod_cast b), by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  · rintro ⟨k, _, h₁, h₂⟩
    refine ⟨k, ((Nat.floor_eq_iff (by positivity)).mpr ⟨?_, ?_⟩).symm⟩
    · apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
      rw [hpow]; exact_mod_cast h₁
    · apply lt_of_pow_lt_pow_left₀ 3 (by positivity)
      rw [hpow]; exact_mod_cast h₂

theorem common_iff (m : ℕ) :
    let hit (D m : ℕ) := decide (m ^ 3 ≤ D * (Nat.nthRoot 3 (((m+1)^3-1)/D))^3)
    (InBeatty ((2 : ℝ) ^ ((1 : ℝ) / 3)) m ∧ InBeatty ((2 : ℝ) ^ ((2 : ℝ) / 3)) m) ↔
      (hit 2 m && hit 4 m) = true := by
  /- Largest k such that D*k³ < (m+1)³, when D is positive. -/
  let lastCandidate (D m : ℕ) := Nat.nthRoot 3 (((m + 1) ^ 3 - 1) / D)

  /- Exact membership test using a single integer cube root. -/
  let hit (D m : ℕ) : Bool := decide (m ^ 3 ≤ D * (lastCandidate D m) ^ 3)

  have le_lastCandidate {D m k : ℕ} (hD : 0 < D) :
      k ≤ lastCandidate D m ↔ D * k ^ 3 < (m + 1) ^ 3 := by
    dsimp only [lastCandidate]
    rw [Nat.le_nthRoot_iff (by decide), Nat.le_div_iff_mul_le hD, Nat.mul_comm]
    have : 0 < (m + 1) ^ 3 := by positivity
    omega

  have hit_iff_cubes (D m : ℕ) (hD : 0 < D) :
      hit D m = true ↔ ∃ k ≤ m, m ^ 3 ≤ D * k ^ 3 ∧ D * k ^ 3 < (m + 1) ^ 3 := by
    simp only [hit, decide_eq_true_eq]
    constructor
    · intro h
      have hlt : D * lastCandidate D m ^ 3 < (m + 1) ^ 3 := (le_lastCandidate hD).mp le_rfl
      have hmono : (lastCandidate D m) ^ 3 ≤ D * (lastCandidate D m) ^ 3 :=
        Nat.le_mul_of_pos_left _ hD
      have hb := lt_of_pow_lt_pow_left₀ 3 (by omega : 0 ≤ m + 1) (hmono.trans_lt hlt)
      exact ⟨_, by omega, h, hlt⟩
    · rintro ⟨k, _, hl, hu⟩
      have hk := (le_lastCandidate hD).mpr hu
      exact hl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk _))
  have cube (t : ℝ) : ((2 : ℝ) ^ (t / 3)) ^ 3 = (2 : ℝ) ^ t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]
    congr 1
    ring
  have h₁ : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (2 : ℕ) := by rw [cube]; norm_num
  have h₂ : ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = (4 : ℕ) := by rw [cube]; norm_num
  change _ ↔ (hit 2 m && hit 4 m) = true
  rw [inBeatty_cubes (Real.one_le_rpow (by norm_num) (by norm_num)) h₁,
    inBeatty_cubes (Real.one_le_rpow (by norm_num) (by norm_num)) h₂,
    ← hit_iff_cubes 2 m (by decide), ← hit_iff_cubes 4 m (by decide), Bool.and_eq_true]

/-- Every finite prefix of the common-term indicator recurs at an arbitrarily large odd shift. -/
lemma recurring_prefix (w : ℕ → Bool) (hw : ∀ j, w j = true ↔
    InBeatty ((2:ℝ)^((1:ℝ)/3)) (j+1) ∧ InBeatty ((2:ℝ)^((2:ℝ)/3)) (j+1)) (L T : ℕ) :
    ∃ q : ℕ, T ≤ q ∧ Odd q ∧ ∀ j < L, w (q+j) = w j := by
  obtain ⟨α,β,ha,hb,ia,ib,hs,hp,la,ua,lb,ub⟩ := cubic_parameters
  obtain ⟨ε,hε,shift⟩ := transfer (α:=α) (β:=β) (by linarith) (by linarith) ia ib L
  obtain ⟨q,hq,_,odd,u,v,hu,hv⟩ := odd_returns_above α β hs hp la ua lb ub ε hε T
  refine ⟨q,hq,odd,?_⟩
  intro j hj
  apply Bool.eq_iff_iff.mpr
  have m := shift q u v hu hv (j+1) (by omega) (by omega)
  rwa [ha,hb,← hw,show j+1+q = q+j+1 by omega,← hw] at m

lemma prefix_walk_step (w : ℕ → Bool) (n : ℕ) :
    let G (N : ℕ) : ℤ := 2 * (((Finset.range N).filter fun j => w j = true).card : ℤ) - N
    G (n+1) = G n + if w n = true then 1 else -1 := by
  dsimp only
  rw [Finset.range_add_one,Finset.filter_insert]
  have hn : n ∉ (Finset.range n).filter fun i => w i = true := by simp
  cases e : w n <;> simp [hn] <;> omega

/-- Translating both extremal heights by the same offset forces that offset to be zero. -/
lemma unbounded_walk {w : ℕ → Bool}
    (recurs : ∀ L : ℕ, ∃ d, Odd d ∧ ∀ j < L, w (d+j) = w j) :
    let G (N : ℕ) : ℤ := 2 * (((Finset.range N).filter fun j => w j = true).card : ℤ) - N
    ¬ (BddBelow (Set.range G) ∧ BddAbove (Set.range G)) := by
  intro G
  have g0 : G 0 = 0 := by simp [G]
  have st (n : ℕ) : G (n+1) = G n + if w n = true then 1 else -1 := prefix_walk_step w n
  rintro ⟨lower,upper⟩
  have nonempty : (Set.range (G)).Nonempty := ⟨_,0,rfl⟩
  obtain ⟨a,ha⟩ := Int.csInf_mem nonempty lower
  obtain ⟨b,hb⟩ := Int.csSup_mem nonempty upper
  have low (i : ℕ) : G a ≤ G i := ha.trans_le (csInf_le lower (Set.mem_range_self _))
  have high (i : ℕ) : G i ≤ G b := (le_csSup upper (Set.mem_range_self _)).trans_eq hb.symm
  let L := max a b
  obtain ⟨d,hd,hrec⟩ := recurs L
  have offset (i : ℕ) (hi : i ≤ L) : G (d+i) = G d + G i := by
    induction i with
    | zero => simp [g0]
    | succ i ih =>
      rw [show d + (i+1) = (d+i)+1 by omega, st, st i,
        hrec i (by omega), ih (by omega), add_assoc]
  have dmin := low (d+a)
  have dmax := high (d+b)
  rw [offset a (Nat.le_max_left ..)] at dmin
  rw [offset b (Nat.le_max_right ..)] at dmax
  obtain ⟨k,hk⟩ := hd
  dsimp [G] at dmin dmax
  omega

/-- At a reversed prefix, the endpoint height minus a prefix height is another actual height. -/
lemma walk_reflect {w : ℕ → Bool} {L K : ℕ} (ctr : L ≤ K ∧ (∀ j < L, w (K-1-j) = w j)) (n : ℕ) (hn : n ≤ L) :
    let G (N : ℕ) : ℤ := 2 * (((Finset.range N).filter fun j => w j = true).card : ℤ) - N
    G (K-n) = G K - G n := by
  intro G
  have g0 : G 0 = 0 := by simp [G]
  have st (i : ℕ) : G (i+1) = G i + if w i = true then 1 else -1 := prefix_walk_step w i
  induction n with
  | zero => simp [g0]
  | succ n ih =>
    have hk := ctr.1
    have wstep := st (K-(n+1))
    rw [show K-(n+1)+1 = K-n by omega,show K-(n+1) = K-1-n by omega,ctr.2 n (by omega),ih (by omega)] at wstep
    rw [show K-(n+1) = K-1-n by omega,st]
    omega

lemma signed_unbounded (w : ℕ → Bool) :
    let G (N : ℕ) : ℤ := 2 * (((Finset.range N).filter fun j => w j = true).card : ℤ) - N
    ¬ (BddBelow (Set.range G) ∧ BddAbove (Set.range G)) →
    (∃ C : ℤ, ∀ L : ℕ, ∃ K : ℕ, (L ≤ K ∧ (∀ j < L, w (K-1-j) = w j)) ∧ G K ≤ C) →
    (∃ C : ℤ, ∀ L : ℕ, ∃ K : ℕ, (L ≤ K ∧ (∀ j < L, w (K-1-j) = w j)) ∧ C ≤ G K) →
    (∀ z : ℤ, ∃ n, G n < z) ∧ (∀ z : ℤ, ∃ n, z < G n) := by
  intro G unb lowCenters highCenters
  constructor
  · intro z
    by_contra! lower
    obtain ⟨C,hC⟩ := lowCenters
    apply unb
    refine ⟨⟨z, ?_⟩, C-z, ?_⟩
    · rintro _ ⟨n,rfl⟩
      exact lower n
    · rintro _ ⟨n,rfl⟩
      obtain ⟨K,center,hK⟩ := hC n
      have h := lower (K-n)
      have reflected : G (K-n) = G K - G n := walk_reflect center n le_rfl
      omega
  · intro z
    by_contra! upper
    obtain ⟨C,hC⟩ := highCenters
    apply unb
    refine ⟨⟨C-z, ?_⟩, z, ?_⟩
    · rintro _ ⟨n,rfl⟩
      obtain ⟨K,center,hK⟩ := hC n
      have h := upper (K-n)
      have reflected : G (K-n) = G K - G n := walk_reflect center n le_rfl
      omega
    · rintro _ ⟨n,rfl⟩
      exact upper n

/-- Transfer two-sided unboundedness of a prefix count to the ranked
discrepancy. Every integer occurs infinitely often in the ranked sequence. -/
theorem two_sided (P : ℕ → Prop) (w : ℕ → Bool) (p0 : P 0)
    (hw : ∀ j, w j = true ↔ P (j + 1)) :
    let G := fun N : ℕ => 2 * (((Finset.range N).filter (fun i => w i = true)).card : ℤ) - N
    let f := fun n : ℕ => (Nat.nth P n : ℤ) - 2 * n
    (∀ B : ℤ, ∃ N, G N < B) → (∀ B : ℤ, ∃ N, B < G N) →
    (∀ B : ℤ, ∃ n, f n < B) ∧ (∀ B : ℤ, ∃ n, B < f n) ∧
      ∀ z : ℤ, {n : ℕ | f n = z}.Infinite := by
  classical
  intro G f lo hi
  let O := fun N => ((Finset.range N).filter (fun i => w i = true)).card
  have hc (N : ℕ) : Nat.count P (N + 1) = O N + 1 := by
    rw [Nat.count_succ', if_pos p0, Nat.count_eq_card_filter_range]
    simp [O, hw]
  have inf : (Set.ofPred P).Infinite := by
    intro hf
    obtain ⟨N, exceeds⟩ := hi (2 * hf.toFinset.card)
    have bound := Nat.count_le_card hf (N+1)
    rw [hc] at bound
    change 2 * (hf.toFinset.card : ℤ) < 2 * (O N : ℤ) - N at exceeds
    omega
  have flo (B : ℤ) : ∃ n, f n < B := by
    obtain ⟨N, large⟩ := hi (-B)
    have hcount : O N < Nat.count P (N + 1) := by rw [hc]; omega
    have smaller := Nat.nth_lt_of_lt_count hcount
    refine ⟨O N, ?_⟩
    change -B < 2 * (O N : ℤ) - N at large
    dsimp [f]; omega
  have fhi (B : ℤ) : ∃ n, B < f n := by
    obtain ⟨N, small⟩ := lo (-B - 1)
    have larger := Nat.le_nth_count inf (N + 1)
    rw [hc] at larger
    refine ⟨O N + 1, ?_⟩
    change 2 * (O N : ℤ) - N < -B - 1 at small
    dsimp [f]; omega
  refine ⟨flo, fhi, ?_⟩
  have past (g : ℕ → ℤ) (ug : ∀ B, ∃ n, B < g n) (N : ℕ) (z : ℤ) :
      ∃ n, N < n ∧ z < g n := by
    let I := Finset.range (N+1)
    have ne : I.Nonempty := ⟨0, by simp [I]⟩
    obtain ⟨n, hn⟩ := ug (max z (I.sup' ne g))
    refine ⟨n, ?_, (le_max_left ..).trans_lt hn⟩
    by_contra! hN
    have mem : n ∈ I := Finset.mem_range.mpr (by omega)
    have := Finset.le_sup' (s := I) g mem
    have := (le_max_right z (I.sup' ne g)).trans_lt hn
    omega
  have neg_hi (B : ℤ) : ∃ n, B < -f n := by
    obtain ⟨n, h⟩ := flo (-B)
    exact ⟨n, by omega⟩
  intro z
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨a, ha, above⟩ := past f fhi N z
  obtain ⟨b, hb, below⟩ := past (fun n => -f n) neg_hi a (-z)
  have hit : ∃ k : ℕ, f (a+k) ≤ z := ⟨b-a, by rw [Nat.add_sub_of_le hb.le]; omega⟩
  let k := Nat.find hit
  have at_k : f (a+k) ≤ z := Nat.find_spec hit
  have kn : k ≠ 0 := by intro hz; rw [hz, Nat.add_zero] at at_k; omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero kn
  have prev : ¬ f (a+j) ≤ z := Nat.find_min hit (by change j < k; omega)
  have inc : Nat.nth P (a+j) < Nat.nth P ((a+j)+1) := Nat.nth_strictMono inf (Nat.lt_succ_self (a+j))
  have step : f (a+j) - 1 ≤ f (a+k) := by
    have last : a+k = (a+j)+1 := by omega
    rw [last]; dsimp [f]; omega
  exact ⟨a+k, by change f (a+k) = z; omega, by omega⟩

/-- Transfer absolute unboundedness, also allowing a finite membership set. -/
theorem absolute (P : ℕ → Prop) (w : ℕ → Bool) (p0 : P 0)
    (hw : ∀ j, w j = true ↔ P (j + 1)) :
    let G := fun N : ℕ => 2 * (((Finset.range N).filter (fun i => w i = true)).card : ℤ) - N
    let f := fun n : ℕ => (Nat.nth P n : ℤ) - 2 * n
    (∀ B : ℤ, ∃ N, B < |G N|) → ∀ B : ℤ, ∃ n, B < |f n| := by
  classical
  intro G f unb B
  by_cases hf : (Set.ofPred P).Finite
  · let n := hf.toFinset.card + B.natAbs + 1
    have hn : hf.toFinset.card ≤ n := by dsimp [n]; omega
    have hB := le_abs_self B
    rw [← Int.natCast_natAbs] at hB
    refine ⟨n, ?_⟩
    dsimp [f]
    rw [Nat.nth_of_card_le hf hn]
    have hle : (0 : ℤ) - 2 * n ≤ 0 := by omega
    change B < |(0 : ℤ) - 2 * n|
    rw [abs_of_nonpos hle]
    dsimp [n]; omega
  · let O := fun N => ((Finset.range N).filter (fun i => w i = true)).card
    have hc (N : ℕ) : Nat.count P (N + 1) = O N + 1 := by
      rw [Nat.count_succ', if_pos p0, Nat.count_eq_card_filter_range]
      simp [O, hw]
    obtain ⟨N, exceeds⟩ := unb (B + 1)
    by_cases pos : 0 ≤ G N
    · rw [abs_of_nonneg pos] at exceeds
      have hcount : O N < Nat.count P (N + 1) := by rw [hc]; omega
      have smaller := Nat.nth_lt_of_lt_count hcount
      refine ⟨O N, ?_⟩
      have bound := neg_abs_le (f (O N))
      change B + 1 < 2 * (O N : ℤ) - N at exceeds
      dsimp [f] at bound ⊢; omega
    · rw [abs_of_neg (lt_of_not_ge pos)] at exceeds
      have larger := Nat.le_nth_count hf (N+1)
      rw [hc] at larger
      refine ⟨O N + 1, ?_⟩
      have bound := le_abs_self (f (O N + 1))
      change B + 1 < -(2 * (O N : ℤ) - N) at exceeds
      dsimp [f] at bound ⊢; omega

/-- Simultaneous reflection of finitely many floors at a near-integral return. -/
theorem mirror_floor_window {α : ℝ} (ia : Irrational α) (N : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (q : ℕ) (u : ℤ), |(q : ℝ) * α - u| < ε →
      ∀ m : ℕ, 0 < m → m ≤ N → m ≤ q →
        ⌊((q - m : ℕ) : ℝ) * α⌋ = u - ⌊(m : ℝ) * α⌋ - 1 := by
  induction N with
  | zero => exact ⟨1, by norm_num, by intros; omega⟩
  | succ N ih =>
    obtain ⟨δ, pos, old⟩ := ih
    let x := ((N + 1 : ℕ) : ℝ) * α
    have hx : Irrational x := ia.natCast_mul (Nat.succ_ne_zero N)
    have hl : (⌊x⌋ : ℝ) < x := (Int.floor_le x).lt_of_ne (hx.ne_int _).symm
    have hu := Int.lt_floor_add_one x
    refine ⟨min δ (min (x - ⌊x⌋) (⌊x⌋ + 1 - x)), lt_min pos (lt_min (by linarith) (by linarith)), ?_⟩
    intro q u hq m hm hN hle
    obtain ⟨hδ, nearL, nearU⟩ := lt_min_iff.mp hq |>.imp_right lt_min_iff.mp
    rcases eq_or_lt_of_le hN with rfl | hsmall
    · rw [Nat.cast_sub hle, sub_mul]
      apply Int.floor_eq_iff.mpr
      change ((u - ⌊x⌋ - 1 : ℤ) : ℝ) ≤ (q : ℝ) * α - x ∧
        (q : ℝ) * α - x < ((u - ⌊x⌋ - 1 : ℤ) : ℝ) + 1
      push_cast
      obtain ⟨_, plus⟩ := abs_lt.mp nearL
      obtain ⟨minus, _⟩ := abs_lt.mp nearU
      constructor <;> linarith
    · exact old q u hδ m hm (by omega) hle

private theorem mirror_one {α : ℝ} (ha : 0 < α) (ia : Irrational α) (L : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (q : ℕ) (u : ℤ), L + 3 ≤ q → |(q : ℝ) * α - u| < ε →
      ∀ j < L, InBeatty α⁻¹ (q - 2 - 1 - j + 1) ↔ InBeatty α⁻¹ (j + 1) := by
  obtain ⟨ε, hp, mirror⟩ := mirror_floor_window ia (L + 1)
  refine ⟨ε, hp, ?_⟩
  intro q u hq he j hj
  rw [show q - 2 - 1 - j + 1 = q - ((j+1)+1) by omega,
    inBeatty_iff_jump ha ia (by omega : 0 < q - ((j+1)+1)),
    inBeatty_iff_jump ha ia (Nat.succ_pos j),
    show q - ((j+1)+1) + 1 = q - (j+1) by omega,
    mirror q u he ((j+1)+1) (by omega) (by omega) (by omega),
    mirror q u he (j+1) (by omega) (by omega) (by omega)]
  simp only [Nat.succ_eq_add_one]
  omega

/-- The first L letters of the positive common-membership word recur in reverse
order before endpoint q-2. -/
theorem mirror_transfer {α β : ℝ} (ha : 0 < α) (hb : 0 < β)
    (ia : Irrational α) (ib : Irrational β) (L : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (q : ℕ) (u v : ℤ), L + 3 ≤ q →
      |(q : ℝ) * α - u| < ε → |(q : ℝ) * β - v| < ε →
      ∀ j < L,
        ((InBeatty α⁻¹ (q - 2 - 1 - j + 1) ∧ InBeatty β⁻¹ (q - 2 - 1 - j + 1)) ↔
         (InBeatty α⁻¹ (j + 1) ∧ InBeatty β⁻¹ (j + 1))) := by
  obtain ⟨S, hS, ma⟩ := mirror_one ha ia L
  obtain ⟨T, hT, mb⟩ := mirror_one hb ib L
  refine ⟨min S T, lt_min hS hT, ?_⟩
  intro q u v hq hu hv j hj
  exact and_congr (ma q u hq (lt_min_iff.mp hu).1 j hj) (mb q v hq (lt_min_iff.mp hv).2 j hj)

/-- Arbitrarily long reversed prefixes actually occur arbitrarily far out.
Only their terminal heights remain to be controlled in the two hypotheses. -/
lemma reflection_centers (w : ℕ → Bool) (hw : ∀ j, w j = true ↔
    InBeatty ((2:ℝ)^((1:ℝ)/3)) (j+1) ∧ InBeatty ((2:ℝ)^((2:ℝ)/3)) (j+1)) (L T : ℕ) :
    ∃ K : ℕ, T ≤ K ∧ L ≤ K ∧ ∀ j < L, w (K-1-j) = w j := by
  obtain ⟨α,β,ha,hb,ia,ib,hs,hp,la,ua,lb,ub⟩ := cubic_parameters
  obtain ⟨ε,hε,refl⟩ := mirror_transfer (α:=α) (β:=β) (by linarith) (by linarith) ia ib L
  obtain ⟨q,hq,_,_,u,v,hu,hv⟩ := odd_returns_above α β hs hp la ua lb ub ε hε (L+T+3)
  refine ⟨q-2,by omega,by omega,?_⟩
  intro j hj
  apply Bool.eq_iff_iff.mpr
  have m := refl q u v (by omega) hu hv j hj
  rwa [ha,hb,← hw,← hw] at m

/-- The absolute ranked discrepancy of A347793 is unbounded, without hypotheses. -/
theorem absolute_discrepancy : ∀ B : ℤ, ∃ n : ℕ, B < |d n| := by
  let hit (D m : ℕ) := decide (m ^ 3 ≤ D * (Nat.nthRoot 3 (((m+1)^3-1)/D))^3)
  let w (j : ℕ) := hit 2 (j+1) && hit 4 (j+1)
  let G (N : ℕ) : ℤ := 2 * (((Finset.range N).filter fun j => w j = true).card : ℤ) - N
  let P := fun m : ℕ => InBeatty ((2:ℝ)^((1:ℝ)/3)) m ∧ InBeatty ((2:ℝ)^((2:ℝ)/3)) m
  have p0 : P 0 := ⟨⟨0,by simp⟩,⟨0,by simp⟩⟩
  have hw (j : ℕ) : w j = true ↔ P (j+1) := (common_iff (j+1)).symm
  have ub : ¬ (BddBelow (Set.range G) ∧ BddAbove (Set.range G)) := by
    apply unbounded_walk
    intro L
    obtain ⟨q,_,odd,h⟩ := recurring_prefix w hw L 0
    exact ⟨q,odd,h⟩
  apply absolute P w p0 hw
  intro B
  by_contra! bound
  exact ub ⟨⟨-B,by
    rintro _ ⟨n,rfl⟩
    exact (neg_le_neg (bound n)).trans (neg_abs_le _)⟩, ⟨B,by
    rintro _ ⟨n,rfl⟩
    exact (le_abs_self _).trans (bound n)⟩⟩

/-- Uniform upper bound along some centers for every reflection length. -/
def H1 : Prop :=
    let hit (D m : ℕ) := decide (m ^ 3 ≤ D * (Nat.nthRoot 3 (((m+1)^3-1)/D))^3)
    let w (j : ℕ) := hit 2 (j+1) && hit 4 (j+1)
    let G (N : ℕ) : ℤ := 2 * (((Finset.range N).filter fun j => w j = true).card : ℤ) - N
    ∃ C : ℤ, ∀ L : ℕ, ∃ K : ℕ, (L ≤ K ∧ (∀ j < L, w (K-1-j) = w j)) ∧ G K ≤ C

/-- Uniform lower bound along some centers for every reflection length. -/
def H2 : Prop :=
    let hit (D m : ℕ) := decide (m ^ 3 ≤ D * (Nat.nthRoot 3 (((m+1)^3-1)/D))^3)
    let w (j : ℕ) := hit 2 (j+1) && hit 4 (j+1)
    let G (N : ℕ) : ℤ := 2 * (((Finset.range N).filter fun j => w j = true).card : ℤ) - N
    ∃ C : ℤ, ∀ L : ℕ, ∃ K : ℕ, (L ≤ K ∧ (∀ j < L, w (K-1-j) = w j)) ∧ C ≤ G K

/-- Every integer discrepancy recurs infinitely often under the two center bounds. -/
theorem all_levels (h₁ : H1) (h₂ : H2) :
    (∀ B : ℤ, ∃ n : ℕ, d n < B) ∧ (∀ B : ℤ, ∃ n : ℕ, B < d n) ∧
    ∀ z : ℤ, {n : ℕ | d n = z}.Infinite := by
  let hit (D m : ℕ) := decide (m ^ 3 ≤ D * (Nat.nthRoot 3 (((m+1)^3-1)/D))^3)
  let w (j : ℕ) := hit 2 (j+1) && hit 4 (j+1)
  let G (N : ℕ) : ℤ := 2 * (((Finset.range N).filter fun j => w j = true).card : ℤ) - N
  let P := fun m : ℕ => InBeatty ((2:ℝ)^((1:ℝ)/3)) m ∧ InBeatty ((2:ℝ)^((2:ℝ)/3)) m
  have p0 : P 0 := ⟨⟨0,by simp⟩,⟨0,by simp⟩⟩
  have hw (j : ℕ) : w j = true ↔ P (j+1) := (common_iff (j+1)).symm
  have ub : ¬ (BddBelow (Set.range G) ∧ BddAbove (Set.range G)) := by
    apply unbounded_walk
    intro L
    obtain ⟨q,_,odd,h⟩ := recurring_prefix w hw L 0
    exact ⟨q,odd,h⟩
  obtain ⟨lo,hi⟩ := signed_unbounded w ub h₁ h₂
  exact two_sided P w p0 hw lo hi

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a347793.main := by
  intro h₁ h₂
  obtain ⟨lo,hi,levels⟩ := all_levels h₁ h₂
  exact ⟨lo,hi,levels 0⟩

end OMA.R_oeis_a347793_R1
