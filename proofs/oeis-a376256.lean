import OMAStatements.S_oeis_a376256

namespace CyclePreimages
open ArithmeticFunction

inductive MapKind | phi | sigma deriving DecidableEq

def value : MapKind → ℕ → ℕ
  | .phi => Nat.totient
  | .sigma => sigma 1

private theorem value_mul (f : MapKind) {x y : ℕ} (h : x.Coprime y) :
    value f (x*y) = value f x * value f y := by
  cases f with
  | phi => exact Nat.totient_mul h
  | sigma => exact isMultiplicative_sigma.map_mul_of_coprime h

private theorem value_pos (f : MapKind) {n : ℕ} (hn : n ≠ 0) : 0 < value f n := by
  cases f with
  | phi => exact Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  | sigma =>
    rw [value, sigma_one_apply]
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, Nat.one_mem_divisors.mpr hn, by decide⟩

/-- Sum of divisors of a prime power. -/
def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => 1 + p * geom p e

private lemma geom_sum (p e : ℕ) : geom p e = ∑ i ∈ Finset.range (e+1), p^i := by
  induction e with
  | zero => simp [geom]
  | succ e ih =>
    rw [geom, ih, Finset.sum_range_succ' (fun i => p^i) (e+1), Finset.mul_sum]
    simp [pow_succ', Nat.add_comm]

def weight (f : MapKind) (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => match f with
    | .phi => p ^ e * (p-1)
    | .sigma => geom p (e+1)

private theorem value_pow (f : MapKind) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    value f (p^e) = weight f p e := by
  cases e with
  | zero => cases f <;> simp [value, weight]
  | succ e =>
    cases f with
    | phi => exact Nat.totient_prime_pow_succ hp e
    | sigma => simpa only [value, weight, geom_sum] using
        (sigma_one_apply_prime_pow (i := e+1) hp)

private lemma pow_le_geom (p e : ℕ) : p^e ≤ geom p e := by
  induction e with
  | zero => simp [geom]
  | succ e ih => simpa only [geom, pow_succ'] using
      (Nat.mul_le_mul_left p ih).trans (Nat.le_add_left _ 1)

private theorem exponent_bound (f : MapKind) {p e : ℕ} (hp : p.Prime)
    (h : weight f p e < 2^30) : e < 32 := by
  cases e with
  | zero => decide
  | succ e =>
    have hbase : 2^e ≤ p^e := Nat.pow_le_pow_left hp.two_le _
    have hle : 2^e ≤ weight f p (e+1) := by
      cases f with
      | phi => exact hbase.trans (Nat.le_mul_of_pos_right _ (by have := hp.two_le; omega))
      | sigma => exact hbase.trans ((Nat.pow_le_pow_right hp.pos (Nat.le_succ e)).trans (pow_le_geom p (e+1)))
    have : e < 30 := by_contra fun hn =>
      (Nat.not_le_of_lt (hle.trans_lt h)) (Nat.pow_le_pow_right (by decide) (by omega))
    omega

/-- Subset products of a prime factorization include every divisor. -/
def products : List ℕ → List ℕ
  | [] => [1]
  | p::ps => let ds := products ps; ds ++ ds.map (p * ·)

private theorem mem_products {l : List ℕ} (hl : ∀ p ∈ l, Nat.Prime p) {d : ℕ}
    (hd : d ∣ l.prod) : d ∈ products l := by
  induction l generalizing d with
  | nil => simpa [products] using Nat.dvd_one.mp hd
  | cons p ps ih =>
    have hp := hl p (by simp)
    have hs {b : ℕ} (h : b ∣ ps.prod) := ih (fun q hq => hl q (by simp [hq])) h
    obtain ⟨a,b,ha,hb,hab⟩ := exists_dvd_and_dvd_of_dvd_mul (show d ∣ p * ps.prod from hd)
    rcases (Nat.dvd_prime hp).mp ha with rfl | rfl
    · simp [hab, products, hs hb]
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨b, hs hb, hab.symm⟩)

def divisors (n : ℕ) := (products n.primeFactorsList).eraseDups

private theorem mem_divisors {m d : ℕ} (hm : m ≠ 0) (hd : d ∣ m) : d ∈ divisors m := by
  apply List.mem_eraseDups.mpr
  apply mem_products (fun _ h => Nat.prime_of_mem_primeFactorsList h)
  rwa [Nat.prod_primeFactorsList hm]

/-- If p divides x then the prime-power contribution to value(x) divides the target.
For phi this makes p−1 a divisor. For sigma, p divides d−1 for some divisor d. -/
def basesFrom (f : MapKind) (ds : List ℕ) : List ℕ :=
  match f with
  | .phi => (ds.map (·+1)).filter Nat.Prime
  | .sigma => (ds.flatMap (fun d => (d-1).primeFactorsList)).eraseDups

def bases (f : MapKind) (m : ℕ) := basesFrom f (divisors m)

private lemma base_prime (f : MapKind) (m : ℕ) {p : ℕ} (h : p ∈ bases f m) : p.Prime := by
  cases f with
  | phi => simpa [bases] using (List.mem_filter.mp h).2
  | sigma =>
    obtain ⟨d, _, hd⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp h)
    exact Nat.prime_of_mem_primeFactorsList hd

private lemma base_mem (f : MapKind) {p m : ℕ} (hm : m ≠ 0) (hp : p.Prime) (e : ℕ)
    (h : weight f p (e+1) ∣ m) : p ∈ bases f m := by
  cases f with
  | phi =>
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨p-1, mem_divisors hm ?_, by have := hp.two_le; omega⟩, by simpa using hp⟩
    exact dvd_trans (dvd_mul_left _ _) h
  | sigma =>
    apply List.mem_eraseDups.mpr
    refine List.mem_flatMap.mpr ⟨geom p (e+1), mem_divisors hm h, ?_⟩
    have hg : 0 < geom p e := (Nat.pow_pos hp.pos).trans_le (pow_le_geom p e)
    have hpos := Nat.mul_pos hp.pos hg
    simp only [geom, Nat.add_sub_cancel_left]
    exact (Nat.mem_primeFactorsList (by omega)).mpr ⟨hp, dvd_mul_right _ _⟩


/-- Try each exponent of the next candidate prime and divide its contribution out. -/
def recover (f : MapKind) : List ℕ → ℕ → List ℕ
  | [], m => if m = 1 then [1] else []
  | p::ps, m => (List.range 32).flatMap fun e =>
      let w := weight f p e
      if w ∣ m then (recover f ps (m/w)).map (p^e * ·) else []

private lemma split_value (f : MapKind) {p x : ℕ} (hp : p.Prime) (hx : x ≠ 0) :
    value f x = weight f p (x.factorization p) * value f (x / p^(x.factorization p)) := by
  have h := value_mul f ((Nat.coprime_ordCompl hp hx).pow_left (x.factorization p))
  rw [value_pow f hp, Nat.ordProj_mul_ordCompl_eq_self] at h
  exact h

private lemma recover_complete (f : MapKind) (ps : List ℕ) (hp : ∀ p ∈ ps, Nat.Prime p)
    (x : ℕ) (hx : x ≠ 0) (hm : value f x < 2^30)
    (cover : ∀ p, Nat.Prime p → p ∣ x → p ∈ ps) : x ∈ recover f ps (value f x) := by
  induction ps generalizing x with
  | nil =>
    have h : x = 1 := by
      by_contra h
      exact List.not_mem_nil (cover x.minFac (Nat.minFac_prime h) x.minFac_dvd)
    subst x
    cases f <;> simp [value, recover]
  | cons p ps ih =>
    have hprime := hp p (by simp)
    let e := x.factorization p
    let y := x / p^e
    have hxy : p^e * y = x := Nat.ordProj_mul_ordCompl_eq_self x p
    have hy : y ≠ 0 := by rintro h; exact hx (by simpa [h] using hxy.symm)
    have hval : value f x = weight f p e * value f y := split_value f hprime hx
    have hw : 0 < weight f p e := by rw [← value_pow f hprime]; exact value_pos f (pow_ne_zero _ hprime.ne_zero)
    have hypos := value_pos f hy
    have hy' : value f y < 2^30 :=
      (Nat.le_mul_of_pos_left _ hw).trans_lt (hval ▸ hm)
    have he : e < 32 := exponent_bound f hprime ((Nat.le_mul_of_pos_right _ hypos).trans_lt (hval ▸ hm))
    have hc q (hq : Nat.Prime q) (hd : q ∣ y) : q ∈ ps := by
      have := cover q hq (hd.trans (Nat.ordCompl_dvd x p))
      rcases List.mem_cons.mp this with rfl | h
      · exact (Nat.not_dvd_ordCompl hprime hx hd).elim
      · exact h
    have hi := ih (fun q hq => hp q (by simp [hq])) y hy hy' hc
    apply List.mem_flatMap.mpr
    refine ⟨e, List.mem_range.mpr he, ?_⟩
    simp only [hval, dvd_mul_right, if_true, Nat.mul_div_cancel_left _ hw]
    exact List.mem_map.mpr ⟨y, hi, hxy⟩

def inverse (f : MapKind) (m : ℕ) := recover f (bases f m) m

private theorem inverse_complete (f : MapKind) {x m : ℕ} (hm : 0 < m) (hb : m < 2^30)
    (h : value f x = m) : x ∈ inverse f m := by
  have hx : x ≠ 0 := by rintro rfl; cases f <;> simp [value] at h <;> omega
  subst m
  apply recover_complete f _ (fun _ hp => base_prime f _ hp) x hx hb
  intro p hp hd
  have he := hp.factorization_pos_of_dvd hx hd
  obtain ⟨e, heq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt he)
  apply base_mem f hm.ne' hp e
  rw [split_value f hp hx, heq]
  exact dvd_mul_right _ _

/-- Certificates store divisors and candidate prime bases so the kernel need not
trial-divide the same large integers at every node of the inverse tree. -/
private structure Row where
  m : ℕ
  ds : List ℕ
  ps : List ℕ

private def root : Row := ⟨254731536, [1, 6121, 17, 104057, 289, 1768969, 3, 18363, 51, 312171, 867, 5306907, 9, 55089, 153, 936513, 2601, 15920721, 2, 12242, 34, 208114, 578, 3537938, 6, 36726, 102, 624342, 1734, 10613814, 18, 110178, 306, 1873026, 5202, 31841442, 4, 24484, 68, 416228, 1156, 7075876, 12, 73452, 204, 1248684, 3468, 21227628, 36, 220356, 612, 3746052, 10404, 63682884, 8, 48968, 136, 832456, 2312, 14151752, 24, 146904, 408, 2497368, 6936, 42455256, 72, 440712, 1224, 7492104, 20808, 127365768, 16, 97936, 272, 1664912, 4624, 28303504, 48, 293808, 816, 4994736, 13872, 84910512, 144, 881424, 2448, 14984208, 41616, 254731536], [2, 3, 7, 103, 19, 307, 31841443, 5, 7075877, 13, 73453, 3469, 21227629, 37, 220357, 613, 3746053, 137, 832457, 409, 73, 20809, 17, 13873, 41617]⟩

private def middle : List Row := [
  ⟨254808457, [1, 73453, 3469, 254808457], [2, 3, 6121, 17, 7, 101, 15017]⟩,
  ⟨255564299, [1, 832457, 307, 255564299], [2, 17, 6121, 3, 11, 29, 23563]⟩,
  ⟨261807449, [1, 7075877, 37, 261807449], [2, 17, 6121, 3, 7, 4675133]⟩,
  ⟨275959177, [1, 21227629, 13, 275959177], [2, 3, 17, 6121, 197, 58367]⟩,
  ⟨403324989, [1, 7075877, 19, 134441663, 3, 21227631, 57, 403324989], [2, 17, 6121, 3, 137, 490663, 5, 337, 6299, 7, 11, 9166477]⟩,
  ⟨445780209, [1, 21227629, 7, 148593403, 3, 63682887, 21, 445780209], [2, 3, 17, 6121, 193, 42773, 31841443, 5, 41, 331, 2053]⟩,
  ⟨445780251, [1, 7075877, 7, 49531139, 3, 21227631, 21, 148593417, 9, 63682893, 63, 445780251], [2, 17, 6121, 3, 19, 47, 27733, 5, 337, 6299, 31, 191, 3137, 7, 13, 53, 3301, 23, 77527]⟩,
  ⟨477621645, [1, 31841443, 5, 159207215, 3, 95524329, 15, 477621645], [2, 3, 17, 6121, 79603607, 43, 277687, 7, 293, 407527]⟩,
  ⟨509463088, [1, 31841443, 2, 63682886, 4, 127365772, 8, 254731544, 16, 509463088], [2, 3, 17, 6121, 5, 7, 47, 38713, 13, 199, 16411, 11, 191, 263, 461, 23, 211, 4999]⟩,
  ⟨509616914, [1, 73453, 3469, 254808457, 2, 146906, 6938, 509616914], [2, 3, 6121, 17, 7, 101, 15017, 5, 11, 2671, 991, 13, 29, 71, 79, 241]⟩,
  ⟨511128598, [1, 832457, 307, 255564299, 2, 1664914, 614, 511128598], [2, 17, 6121, 3, 11, 29, 23563, 19, 29209, 613, 7, 24339457]⟩,
  ⟨523614898, [1, 7075877, 37, 261807449, 2, 14151754, 74, 523614898], [2, 17, 6121, 3, 7, 4675133, 11, 2269, 73, 13, 344257]⟩,
  ⟨537766652, [1, 7075877, 19, 134441663, 2, 14151754, 38, 268883326, 4, 28303508, 76, 537766652], [2, 17, 6121, 3, 137, 490663, 7, 11, 2269, 37, 5, 1195037, 29, 293, 3331, 59, 109, 83621]⟩,
  ⟨551918354, [1, 21227629, 13, 275959177, 2, 42455258, 26, 551918354], [2, 3, 17, 6121, 197, 58367, 13, 199, 16411, 5, 7, 1091, 72269]⟩,
  ⟨594373612, [1, 21227629, 7, 148593403, 2, 42455258, 14, 297186806, 4, 84910516, 28, 594373612], [2, 3, 17, 6121, 193, 42773, 13, 199, 16411, 5, 1103, 53887, 631, 8971, 59, 97, 2663]⟩,
  ⟨636828860, [1, 31841443, 5, 159207215, 2, 63682886, 10, 318414430, 4, 127365772, 20, 636828860], [2, 3, 17, 6121, 79603607, 5, 7, 47, 38713, 523, 22549, 13, 199, 16411, 19, 73, 131, 66593]⟩,
  ⟨764194632, [1, 31841443, 3, 95524329, 2, 63682886, 6, 191048658, 4, 127365772, 12, 382097316, 8, 254731544, 24, 764194632], [2, 3, 17, 6121, 43, 277687, 5, 7, 47, 38713, 191048657, 13, 199, 16411, 11, 19, 67, 173, 347, 191, 263, 461, 23, 29, 137, 192347]⟩,
  ⟨764194644, [1, 21227629, 3, 63682887, 9, 191048661, 2, 42455258, 6, 127365774, 18, 382097322, 4, 84910516, 12, 254731548, 36, 764194644], [2, 3, 17, 6121, 31841443, 5, 11, 31, 109, 257, 13, 199, 16411, 127365773, 23, 107, 9133, 631, 8971, 7, 61, 85223, 764194643]⟩,
  ⟨764194716, [1, 7075877, 3, 21227631, 9, 63682893, 27, 191048679, 2, 14151754, 6, 42455262, 18, 127365786, 54, 382097358, 4, 28303508, 12, 84910524, 36, 254731572, 108, 764194716], [2, 17, 6121, 5, 337, 6299, 7, 13, 53, 3301, 97, 937, 1051, 3, 11, 2269, 103, 412187, 43, 34847, 47, 172973, 29, 293, 3331, 37, 2294879, 254731571, 107, 4447, 34369]⟩,
  ⟨806649978, [1, 7075877, 19, 134441663, 3, 21227631, 57, 403324989, 2, 14151754, 38, 268883326, 6, 42455262, 114, 806649978], [2, 17, 6121, 3, 137, 490663, 5, 337, 6299, 7, 11, 9166477, 2269, 37, 1195037, 103, 412187, 113, 31, 3717281]⟩,
  ⟨891560418, [1, 21227629, 7, 148593403, 3, 63682887, 21, 445780209, 2, 42455258, 14, 297186806, 6, 127365774, 42, 891560418], [2, 3, 17, 6121, 193, 42773, 31841443, 5, 41, 331, 2053, 13, 199, 16411, 1103, 53887, 127365773, 11, 81050947]⟩,
  ⟨891560502, [1, 7075877, 7, 49531139, 3, 21227631, 21, 148593417, 9, 63682893, 63, 445780251, 2, 14151754, 14, 99062278, 6, 42455262, 42, 297186834, 18, 127365786, 126, 891560502], [2, 17, 6121, 3, 19, 47, 27733, 5, 337, 6299, 31, 191, 3137, 7, 13, 53, 3301, 23, 77527, 11, 2269, 33020759, 103, 412187, 41, 257, 1156369, 43, 34847, 68581577]⟩,
  ⟨955243290, [1, 31841443, 5, 159207215, 3, 95524329, 15, 477621645, 2, 63682886, 10, 318414430, 6, 191048658, 30, 955243290], [2, 3, 17, 6121, 79603607, 43, 277687, 7, 293, 407527, 5, 47, 38713, 523, 22549, 191048657, 29, 11, 13, 136327]⟩]

private def last : List Row := [
  ⟨509463092, [1, 127365773, 2, 254731546, 4, 509463092], [2, 3, 5]⟩,
  ⟨509463142, [1, 254731571, 2, 509463142], [2, 3]⟩,
  ⟨573145971, [1, 191048657, 3, 573145971], [2]⟩,
  ⟨636828865, [1, 127365773, 5, 636828865], [2]⟩,
  ⟨764194643, [1, 764194643], [2]⟩]

private def Covers (f : MapKind) (r : Row) (next : List Row) : Prop :=
  (inverse f r.m).all (fun n => (next.map Row.m).contains n) = true

private theorem certify (f : MapKind) (r : Row) (next : List Row)
    (hd : divisors r.m = r.ds) (hp : basesFrom f r.ds = r.ps)
    (hc : (recover f r.ps r.m).all (fun n => (next.map Row.m).contains n) = true) :
    Covers f r next := by
  simpa only [Covers, inverse, bases, hd, hp] using hc

private theorem predecessor (f : MapKind) {r : Row} {next : List Row} (h : Covers f r next)
    (small : 0 < r.m ∧ r.m < 2^30) {x : ℕ} (he : value f x = r.m) :
    ∃ s ∈ next, s.m = x :=
  List.mem_map.mp (List.contains_iff_mem.mp (List.all_eq_true.mp h x
    (inverse_complete f small.1 small.2 he)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem root_cover : Covers .phi root middle := by
  unfold root
  all_goals
    apply certify
    · simp only [divisors, Nat.primeFactorsList_ofNat]
      decide +kernel
    · simp only [basesFrom, List.map_cons, List.map_nil, Nat.reduceAdd, List.filter_cons, List.filter_nil]
      norm_num
    · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem middle_cover {r : Row} (h : r ∈ middle) : Covers .sigma r last := by
  simp only [middle, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    apply certify
    · simp only [divisors, Nat.primeFactorsList_ofNat]
      decide +kernel
    · simp only [basesFrom, List.flatMap_cons, List.flatMap_nil, Nat.reduceSub, Nat.primeFactorsList_ofNat]
      rfl
    · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem last_cover {r : Row} (h : r ∈ last) : Covers .phi r [] := by
  simp only [last, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  all_goals
    apply certify
    · simp only [divisors, Nat.primeFactorsList_ofNat]
      decide +kernel
    · simp only [basesFrom, List.map_cons, List.map_nil, Nat.reduceAdd, List.filter_cons, List.filter_nil]
      norm_num
    · decide +kernel

open OMA.S_oeis_a376256

private theorem no_two_steps (x : ℕ) : f (f x) ≠ 254731536 := by
  intro h
  obtain ⟨t, ht, et⟩ := predecessor .phi root_cover (by decide) (x := sigma 1 (f x)) h
  have middleSmall : middle.all (fun r => decide (0 < r.m ∧ r.m < 2^30)) = true := by decide
  obtain ⟨y, hy, ey⟩ := predecessor .sigma (middle_cover ht)
    (of_decide_eq_true (List.all_eq_true.mp middleSmall t ht)) (x := f x) et.symm
  have lastSmall : last.all (fun r => decide (0 < r.m ∧ r.m < 2^30)) = true := by decide
  obtain ⟨_, hz, _⟩ := predecessor .phi (last_cover hy)
    (of_decide_eq_true (List.all_eq_true.mp lastSmall y hy)) (x := sigma 1 x) ey.symm
  exact List.not_mem_nil hz



end CyclePreimages

theorem OMA.solution : type_of% @OMA.S_oeis_a376256.main := by
  rintro ⟨k, hk, hreturn, _⟩
  have twice : (OMA.S_oeis_a376256.f)^[(k+k)] 254731536 = 254731536 := by
    rw [Function.iterate_add_apply, hreturn, hreturn]
  obtain ⟨j,hj⟩ : ∃ j, k+k = j+2 := ⟨k+k-2, by omega⟩
  rw [hj, Function.iterate_succ_apply', Function.iterate_succ_apply'] at twice
  exact CyclePreimages.no_two_steps _ twice
