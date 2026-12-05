import OMAReductions.R_oeis_a072124_R1
import Mathlib

/-!
Step oeis-a072124.R1.H1: hypothesis H1 of reduction oeis-a072124.R1.
Credit: @RGerhardt-Pressmind

The number of digits 1 of k! is computed inside the kernel for every k < 27337. A factorial has up to
109422 decimal digits, so the digits are handled as a packed vector: the base 10^2048 digits of k! are
obtained by repeated division (`tree`) and stored in fields of 16384 bits. An unverified routine (`down`)
splits the fields down to one decimal digit per byte. The result is then checked: all bytes are decimal
digits (`okDigits`), and combining neighbouring fields again (`up`, with a verified mask lemma) gives
back the packed base 10^2048 digits. So the bytes are the decimal digits of k!, and the bytes equal to 1
are counted with two more combination steps (`cnt`). The counts are compared with a certificate (`CERT`,
14 bits per factorial) in small ranges of k, because the kernel keeps every intermediate value of a
computation; the range certificates are definitions so that they are checked one after the other.
Finally the distinct certificate entries up to 10000 are counted with a bit mask (`fin`).
-/
namespace OMA.A072124

/-- `ones w m = 1 + 2^w + ... + 2^(w(m-1))`. -/
def ones (w m : ℕ) : ℕ := (2 ^ (w * m) - 1) / (2 ^ w - 1)

/-- Trusted: combine neighbouring fields of `h` bits into fields of `2 * h` bits, `lo + D * hi`. -/
def up1 (h m D P : ℕ) : ℕ :=
  let E := P &&& ((2 ^ h - 1) * ones (2 * h) m)
  E + D * ((P - E) >>> h)

/-- The `m` least significant base-`B` digits of `X`. -/
def chunks (B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | m + 1, X => (X % B) :: chunks B m (X / B)

@[simp] theorem chunks_length (B m X : ℕ) : (chunks B m X).length = m := by
  induction m generalizing X with
  | zero => rfl
  | succ m ih => simp [chunks, ih]

theorem chunks_lt {B : ℕ} (hB : 0 < B) : ∀ (m X x : ℕ), x ∈ chunks B m X → x < B := by
  intro m
  induction m with
  | zero => intro X x hx; simp [chunks] at hx
  | succ m ih =>
    intro X x hx
    simp only [chunks, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.mod_lt _ hB
    · exact ih _ _ hx

theorem ofDigits_chunks (B : ℕ) : ∀ (m X : ℕ), Nat.ofDigits B (chunks B m X) = X % B ^ m := by
  intro m
  induction m with
  | zero => intro X; simp [chunks, Nat.mod_one]
  | succ m ih =>
    intro X
    rw [chunks, Nat.ofDigits_cons, ih, pow_succ', Nat.mod_mul]

theorem ofDigits_chunks_of_lt {B m X : ℕ} (h : X < B ^ m) :
    Nat.ofDigits B (chunks B m X) = X := by
  rw [ofDigits_chunks, Nat.mod_eq_of_lt h]

theorem chunks_ofDigits {B : ℕ} : ∀ (l : List ℕ), (∀ x ∈ l, x < B) →
    chunks B l.length (Nat.ofDigits B l) = l := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    have ha : a < B := h a (by simp)
    have hl : ∀ x ∈ l, x < B := fun x hx => h x (by simp [hx])
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) ha
    simp only [List.length_cons, chunks, Nat.ofDigits_cons]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.add_mul_div_left _ _ hB,
      Nat.div_eq_of_lt ha, zero_add, ih hl]

theorem chunks_ofDigits' {B m : ℕ} (l : List ℕ) (hm : l.length = m) (h : ∀ x ∈ l, x < B) :
    chunks B m (Nat.ofDigits B l) = l := by
  subst hm; exact chunks_ofDigits l h

theorem ofDigits_map_add (B : ℕ) (f g : ℕ → ℕ) (l : List ℕ) :
    Nat.ofDigits B (l.map fun u => f u + g u) =
      Nat.ofDigits B (l.map f) + Nat.ofDigits B (l.map g) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, Nat.ofDigits_cons, ih]
    ring

theorem ofDigits_map_mul (B c : ℕ) (f : ℕ → ℕ) (l : List ℕ) :
    Nat.ofDigits B (l.map fun u => c * f u) = c * Nat.ofDigits B (l.map f) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, Nat.ofDigits_cons, ih]
    ring

theorem ofDigits_replicate_one (B m : ℕ) :
    Nat.ofDigits B (List.replicate m 1) = ∑ k ∈ Finset.range m, B ^ k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, ih, Finset.sum_range_succ', Finset.mul_sum]
    simp [pow_succ, mul_comm, add_comm]

theorem ones_eq (w m : ℕ) (hw : 0 < w) : ones w m = Nat.ofDigits (2 ^ w) (List.replicate m 1) := by
  have h2 : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  rw [ofDigits_replicate_one, Nat.geomSum_eq h2, ones, pow_mul]

theorem mul_ones_eq (w m c : ℕ) (hw : 0 < w) :
    c * ones w m = Nat.ofDigits (2 ^ w) (List.replicate m c) := by
  rw [ones_eq w m hw]
  have := ofDigits_map_mul (2 ^ w) c (fun u => u) (List.replicate m 1)
  simpa [List.map_replicate] using this.symm

theorem chunks_mul_ones (w m c : ℕ) (hw : 0 < w) (hc : c < 2 ^ w) :
    chunks (2 ^ w) m (c * ones w m) = List.replicate m c := by
  rw [mul_ones_eq w m c hw]
  exact chunks_ofDigits' _ (by simp) (by intro x hx; rw [List.eq_of_mem_replicate hx]; exact hc)

theorem chunks_and (w : ℕ) : ∀ (m X Y : ℕ), chunks (2 ^ w) m (X &&& Y) =
    List.zipWith (· &&& ·) (chunks (2 ^ w) m X) (chunks (2 ^ w) m Y) := by
  intro m
  induction m with
  | zero => intro X Y; rfl
  | succ m ih =>
    intro X Y
    simp only [chunks, List.zipWith_cons_cons, Nat.and_mod_two_pow, Nat.and_div_two_pow, ih]

theorem zipWith_replicate (f : ℕ → ℕ → ℕ) (c : ℕ) : ∀ (l : List ℕ),
    List.zipWith f l (List.replicate l.length c) = l.map (fun x => f x c) := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.replicate_succ, ih]

theorem chunks_and_const (w m c X : ℕ) (hw : 0 < w) (hc : c < 2 ^ w) :
    chunks (2 ^ w) m (X &&& (c * ones w m)) = (chunks (2 ^ w) m X).map (fun x => x &&& c) := by
  rw [chunks_and, chunks_mul_ones w m c hw hc]
  have := zipWith_replicate (· &&& ·) c (chunks (2 ^ w) m X)
  simpa using this

theorem chunks_sq (b : ℕ) : ∀ (m X : ℕ), chunks b (2 * m) X =
    (chunks (b * b) m X).flatMap (fun v => [v % b, v / b]) := by
  intro m
  induction m with
  | zero => intro X; rfl
  | succ m ih =>
    intro X
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring]
    simp only [chunks, List.flatMap_cons, List.cons_append, List.nil_append]
    rw [ih, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul]

theorem ofDigits_flatMap_pair (D : ℕ) (f g : ℕ → ℕ) (l : List ℕ) :
    Nat.ofDigits D (l.flatMap fun v => [f v, g v]) =
      Nat.ofDigits (D * D) (l.map fun v => f v + D * g v) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
      Nat.ofDigits_cons, ih]
    ring

/-- The combination step as a digit list. -/
theorem up1_eq (h m D P : ℕ) (hh : 0 < h) (hP : P < (2 ^ (2 * h)) ^ m) :
    up1 h m D P = Nat.ofDigits (2 ^ (2 * h))
      ((chunks (2 ^ (2 * h)) m P).map fun u => u % 2 ^ h + D * (u / 2 ^ h)) := by
  have h2 : 0 < 2 * h := by omega
  have hb : 0 < 2 ^ h := by positivity
  have hc : 2 ^ h - 1 < 2 ^ (2 * h) := by
    have : 2 ^ h ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  set l := chunks (2 ^ (2 * h)) m P with hl
  have hEl : chunks (2 ^ (2 * h)) m (P &&& ((2 ^ h - 1) * ones (2 * h) m)) =
      l.map (fun x => x % 2 ^ h) := by
    rw [chunks_and_const (2 * h) m (2 ^ h - 1) P h2 hc]
    simp [hl, Nat.and_two_pow_sub_one_eq_mod]
  have hElt : P &&& ((2 ^ h - 1) * ones (2 * h) m) < (2 ^ (2 * h)) ^ m :=
    lt_of_le_of_lt Nat.and_le_left hP
  have hE : P &&& ((2 ^ h - 1) * ones (2 * h) m) =
      Nat.ofDigits (2 ^ (2 * h)) (l.map (fun x => x % 2 ^ h)) := by
    rw [← hEl, ofDigits_chunks_of_lt hElt]
  have hPl : P = Nat.ofDigits (2 ^ (2 * h)) (l.map fun u => u % 2 ^ h + 2 ^ h * (u / 2 ^ h)) := by
    have : (l.map fun u => u % 2 ^ h + 2 ^ h * (u / 2 ^ h)) = l := by
      simp [Nat.mod_add_div]
    rw [this, hl, ofDigits_chunks_of_lt hP]
  have hPE : P - (P &&& ((2 ^ h - 1) * ones (2 * h) m)) =
      2 ^ h * Nat.ofDigits (2 ^ (2 * h)) (l.map fun u => u / 2 ^ h) := by
    rw [hE]
    conv_lhs => rw [hPl]
    rw [ofDigits_map_add, ofDigits_map_mul]
    omega
  unfold up1
  simp only []
  rw [hPE, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ hb, hE, ofDigits_map_add,
    ofDigits_map_mul]

theorem up1_spec (h m D P : ℕ) (hh : 0 < h) (hD : D < 2 ^ h) (hP : P < (2 ^ (2 * h)) ^ m) :
    up1 h m D P < (2 ^ (2 * h)) ^ m ∧
    Nat.ofDigits (D * D) (chunks (2 ^ (2 * h)) m (up1 h m D P)) =
      Nat.ofDigits D (chunks (2 ^ h) (2 * m) P) := by
  have hb : 0 < 2 ^ h := by positivity
  have hBB : (2 : ℕ) ^ (2 * h) = 2 ^ h * 2 ^ h := by rw [two_mul, pow_add]
  have hB1 : 1 < 2 ^ (2 * h) := Nat.one_lt_two_pow (by omega)
  set l := chunks (2 ^ (2 * h)) m P with hl
  have hlt : ∀ x ∈ l.map (fun u => u % 2 ^ h + D * (u / 2 ^ h)), x < 2 ^ (2 * h) := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    have hu' : u < 2 ^ h * 2 ^ h := by
      rw [← hBB]; exact chunks_lt (by positivity) m P u hu
    have h1 : u % 2 ^ h < 2 ^ h := Nat.mod_lt _ hb
    have h2 : u / 2 ^ h < 2 ^ h := Nat.div_lt_of_lt_mul hu'
    rw [hBB]
    nlinarith [Nat.mul_le_mul (Nat.le_of_lt_succ (Nat.lt_succ_of_le (Nat.le_sub_one_of_lt hD)))
      (Nat.le_sub_one_of_lt h2), Nat.sub_add_cancel hb]
  have hlen : (l.map (fun u => u % 2 ^ h + D * (u / 2 ^ h))).length = m := by simp [hl]
  rw [up1_eq h m D P hh hP]
  refine ⟨?_, ?_⟩
  · have := Nat.ofDigits_lt_base_pow_length hB1 hlt
    rwa [hlen] at this
  · rw [chunks_ofDigits' _ hlen hlt, ← ofDigits_flatMap_pair, hl, hBB, ← chunks_sq]


/-- `n` combination steps starting at level `i`; the result has `q` fields. -/
def up : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, P => P
  | n + 1, i, q, P => up n (i + 1) q (up1 (8 * 2 ^ i) (2 ^ n * q) (10 ^ 2 ^ i) P)

theorem ten_pow_lt (i : ℕ) : 10 ^ 2 ^ i < 2 ^ (8 * 2 ^ i) := by
  rw [pow_mul]
  exact Nat.pow_lt_pow_left (by norm_num) (by positivity)

theorem up_spec : ∀ (n i q P : ℕ), P < (2 ^ (8 * 2 ^ i)) ^ (2 ^ n * q) →
    up n i q P < (2 ^ (8 * 2 ^ (i + n))) ^ q ∧
    Nat.ofDigits (10 ^ 2 ^ (i + n)) (chunks (2 ^ (8 * 2 ^ (i + n))) q (up n i q P)) =
      Nat.ofDigits (10 ^ 2 ^ i) (chunks (2 ^ (8 * 2 ^ i)) (2 ^ n * q) P) := by
  intro n
  induction n with
  | zero =>
    intro i q P hP
    simp only [pow_zero, one_mul] at hP
    exact ⟨by simpa [up] using hP, by simp [up]⟩
  | succ n ih =>
    intro i q P hP
    have hh : 0 < 8 * 2 ^ i := by positivity
    have e1 : 2 * (8 * 2 ^ i) = 8 * 2 ^ (i + 1) := by ring
    have hP' : P < (2 ^ (2 * (8 * 2 ^ i))) ^ (2 ^ n * q) := by
      have : (2 ^ (2 * (8 * 2 ^ i))) ^ (2 ^ n * q) = (2 ^ (8 * 2 ^ i)) ^ (2 ^ (n + 1) * q) := by
        rw [← pow_mul, ← pow_mul]; congr 1; ring
      rw [this]; exact hP
    obtain ⟨h1, h2⟩ := up1_spec (8 * 2 ^ i) (2 ^ n * q) (10 ^ 2 ^ i) P hh (ten_pow_lt i) hP'
    rw [e1] at h1 h2
    obtain ⟨h3, h4⟩ := ih (i + 1) q _ h1
    have e2 : i + 1 + n = i + (n + 1) := by ring
    rw [e2] at h3 h4
    have e3 : (10 : ℕ) ^ 2 ^ i * 10 ^ 2 ^ i = 10 ^ 2 ^ (i + 1) := by
      rw [← pow_add]; congr 1; ring
    have e4 : 2 * (2 ^ n * q) = 2 ^ (n + 1) * q := by ring
    rw [e3, e4] at h2
    exact ⟨by simpa [up] using h3, by simp only [up]; rw [h4, h2]⟩

/-- Pack the `2^t` base-`10^(2^j0)` digits of `N` into fields of `w` bits. -/
def tree (w j0 : ℕ) : ℕ → ℕ → ℕ
  | 0, N => N
  | t + 1, N =>
    tree w j0 t (N - N / 10 ^ 2 ^ (j0 + t) * 10 ^ 2 ^ (j0 + t)) +
      tree w j0 t (N / 10 ^ 2 ^ (j0 + t)) <<< (w * 2 ^ t)

theorem chunks_append (D : ℕ) : ∀ (a c N : ℕ),
    chunks D (a + c) N = chunks D a N ++ chunks D c (N / D ^ a) := by
  intro a
  induction a with
  | zero => intro c N; simp [chunks]
  | succ a ih =>
    intro c N
    rw [show a + 1 + c = (a + c) + 1 by ring]
    simp only [chunks, List.cons_append]
    rw [ih, Nat.div_div_eq_div_mul, pow_succ']

theorem chunks_mod (D : ℕ) : ∀ (a N : ℕ), chunks D a (N % D ^ a) = chunks D a N := by
  intro a
  induction a with
  | zero => intro N; rfl
  | succ a ih =>
    intro N
    simp only [chunks]
    rw [pow_succ', Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, ih]

theorem tree_eq (w j0 : ℕ) : ∀ (t N : ℕ), N < (10 ^ 2 ^ j0) ^ 2 ^ t →
    tree w j0 t N = Nat.ofDigits (2 ^ w) (chunks (10 ^ 2 ^ j0) (2 ^ t) N) := by
  intro t
  induction t with
  | zero =>
    intro N hN
    simp only [pow_zero, pow_one] at hN
    simp [tree, chunks, Nat.mod_eq_of_lt hN]
  | succ t ih =>
    intro N hN
    have hE : (10 : ℕ) ^ 2 ^ (j0 + t) = (10 ^ 2 ^ j0) ^ 2 ^ t := by rw [← pow_mul, pow_add]
    have hpos : 0 < (10 ^ 2 ^ j0) ^ 2 ^ t := by positivity
    have hN' : N < (10 ^ 2 ^ j0) ^ 2 ^ t * (10 ^ 2 ^ j0) ^ 2 ^ t := by
      rw [← pow_add]
      have : 2 ^ t + 2 ^ t = 2 ^ (t + 1) := by ring
      rw [this]; exact hN
    have h1 := ih (N % (10 ^ 2 ^ j0) ^ 2 ^ t) (Nat.mod_lt _ hpos)
    have h2 := ih (N / (10 ^ 2 ^ j0) ^ 2 ^ t) (Nat.div_lt_of_lt_mul hN')
    simp only [tree]
    rw [show N - N / 10 ^ 2 ^ (j0 + t) * 10 ^ 2 ^ (j0 + t) = N % 10 ^ 2 ^ (j0 + t) by
      rw [Nat.mod_def, Nat.mul_comm]]
    rw [hE, h1, h2, chunks_mod, Nat.shiftLeft_eq, show 2 ^ (t + 1) = 2 ^ t + 2 ^ t by ring,
      chunks_append, Nat.ofDigits_append, chunks_length, pow_mul]
    ring

theorem chunks_zero (B : ℕ) : ∀ m, chunks B m 0 = List.replicate m 0 := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih => simp [chunks, ih, List.replicate_succ]

/-- Trusted check that `V < 256^m` and that all `m` bytes of `V` are decimal digits. -/
def okDigits (m V : ℕ) : Bool :=
  Nat.blt V (2 ^ (8 * m)) && Nat.beq (V &&& (240 * ones 8 m)) 0 &&
    Nat.beq ((V + 6 * ones 8 m) &&& (240 * ones 8 m)) 0

theorem add_mul_ones (m c V : ℕ) (l : List ℕ) (hlen : l.length = m)
    (hVl : V = Nat.ofDigits (2 ^ 8) l) :
    V + c * ones 8 m = Nat.ofDigits (2 ^ 8) (l.map (fun x => x + c)) := by
  rw [mul_ones_eq 8 m c (by norm_num)]
  have e : List.replicate m c = l.map (fun _ => c) := by rw [← hlen]; simp
  rw [e, hVl]
  have := ofDigits_map_add (2 ^ 8) (fun x => x) (fun _ => c) l
  simpa using this.symm

theorem okDigits_spec (m V : ℕ) (h : okDigits m V = true) :
    V < (2 ^ 8) ^ m ∧ ∀ x ∈ chunks (2 ^ 8) m V, x < 10 := by
  simp only [okDigits, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h2 := Nat.eq_of_beq_eq_true h2
  have h3 := Nat.eq_of_beq_eq_true h3
  have hV : V < (2 ^ 8) ^ m := by rw [← pow_mul]; exact h1
  obtain ⟨l, hl⟩ : ∃ l, l = chunks (2 ^ 8) m V := ⟨_, rfl⟩
  have hlen : l.length = m := by rw [hl]; simp
  have hVl : V = Nat.ofDigits (2 ^ 8) l := by rw [hl]; exact (ofDigits_chunks_of_lt hV).symm
  have key1 : ∀ x < 256, x &&& 240 = 0 → x < 16 := by decide +kernel
  have key2 : ∀ x < 16, (x + 6) &&& 240 = 0 → x < 10 := by decide +kernel
  have hA : ∀ x ∈ l, x < 16 := by
    have hc := chunks_and_const 8 m 240 V (by norm_num) (by norm_num)
    rw [h2, chunks_zero, ← hl] at hc
    intro x hx
    have hx256 : x < 256 := by
      have := chunks_lt (by norm_num : 0 < 2 ^ 8) m V x (hl ▸ hx)
      simpa using this
    have hmem : x &&& 240 ∈ List.replicate m 0 := by
      rw [hc]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
    exact key1 x hx256 (List.eq_of_mem_replicate hmem)
  have h6 := add_mul_ones m 6 V l hlen hVl
  have hc2 : chunks (2 ^ 8) m (V + 6 * ones 8 m) = l.map (fun x => x + 6) := by
    rw [h6]
    refine chunks_ofDigits' _ (by simp [hlen]) ?_
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have := hA x hx
    norm_num
    omega
  have hc3 := chunks_and_const 8 m 240 (V + 6 * ones 8 m) (by norm_num) (by norm_num)
  rw [h3, chunks_zero, hc2, List.map_map] at hc3
  refine ⟨hV, fun x hx => ?_⟩
  rw [← hl] at hx
  have hmem : (x + 6) &&& 240 ∈ List.replicate m 0 := by
    rw [hc3]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
  exact key2 x (hA x hx) (List.eq_of_mem_replicate hmem)

theorem sum_ind (l : List ℕ) :
    (l.map (fun x => if x = 1 then 128 else 0)).sum = 128 * l.count 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : a = 1
    · subst h; simp [ih]; ring
    · simp [h, ih]

/-- Number of bytes equal to `1` among the `4 * q` bytes of `V`. -/
def cnt (q V : ℕ) : ℕ :=
  (up1 16 q 1 (up1 8 (2 * q) 1
    (((V + 127 * ones 8 (4 * q)) &&& (128 * ones 8 (4 * q))) -
      ((V + 126 * ones 8 (4 * q)) &&& (128 * ones 8 (4 * q))))) % (2 ^ 32 - 1)) / 128

theorem cnt_spec (q V : ℕ) (hV : V < (2 ^ 8) ^ (4 * q))
    (hd : ∀ x ∈ chunks (2 ^ 8) (4 * q) V, x < 10) (hq : 128 * (4 * q) < 2 ^ 32 - 1) :
    cnt q V = (chunks (2 ^ 8) (4 * q) V).count 1 := by
  obtain ⟨l, hl⟩ : ∃ l, l = chunks (2 ^ 8) (4 * q) V := ⟨_, rfl⟩
  rw [← hl] at hd ⊢
  have hlen : l.length = 4 * q := by rw [hl]; simp
  have hVl : V = Nat.ofDigits (2 ^ 8) l := by rw [hl]; exact (ofDigits_chunks_of_lt hV).symm
  have gen : ∀ c : ℕ, c ≤ 127 → (V + c * ones 8 (4 * q)) &&& (128 * ones 8 (4 * q)) =
      Nat.ofDigits (2 ^ 8) (l.map (fun x => (x + c) &&& 128)) := by
    intro c hc
    have hadd := add_mul_ones (4 * q) c V l hlen hVl
    have hlt : ∀ y ∈ l.map (fun x => x + c), y < 2 ^ 8 := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      have := hd x hx
      norm_num
      omega
    have hch : chunks (2 ^ 8) (4 * q) (V + c * ones 8 (4 * q)) = l.map (fun x => x + c) := by
      rw [hadd]; exact chunks_ofDigits' _ (by simp [hlen]) hlt
    have hbound : V + c * ones 8 (4 * q) < (2 ^ 8) ^ (4 * q) := by
      rw [hadd]
      have := Nat.ofDigits_lt_base_pow_length (by norm_num : 1 < 2 ^ 8) hlt
      simpa [hlen] using this
    have hand := chunks_and_const 8 (4 * q) 128 (V + c * ones 8 (4 * q)) (by norm_num)
      (by norm_num)
    rw [hch, List.map_map] at hand
    rw [← ofDigits_chunks_of_lt (lt_of_le_of_lt Nat.and_le_left hbound), hand]
    rfl
  have key : ∀ x < 10,
      (x + 127) &&& 128 = ((x + 126) &&& 128) + (if x = 1 then 128 else 0) := by
    decide +kernel
  have hI : ((V + 127 * ones 8 (4 * q)) &&& (128 * ones 8 (4 * q))) -
      ((V + 126 * ones 8 (4 * q)) &&& (128 * ones 8 (4 * q))) =
      Nat.ofDigits (2 ^ 8) (l.map (fun x => if x = 1 then 128 else 0)) := by
    rw [gen 127 (by norm_num), gen 126 (by norm_num)]
    have : l.map (fun x => (x + 127) &&& 128) =
        l.map (fun x => ((x + 126) &&& 128) + (if x = 1 then 128 else 0)) :=
      List.map_congr_left (fun x hx => key x (hd x hx))
    rw [this, ofDigits_map_add]
    omega
  obtain ⟨li, hli⟩ : ∃ li, li = l.map (fun x => if x = 1 then 128 else 0) := ⟨_, rfl⟩
  rw [← hli] at hI
  have hlilen : li.length = 4 * q := by rw [hli]; simp [hlen]
  have hlilt : ∀ y ∈ li, y < 2 ^ 8 := by
    intro y hy
    rw [hli] at hy
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
    split <;> norm_num
  have hIlt : Nat.ofDigits (2 ^ 8) li < (2 ^ 8) ^ (4 * q) := by
    have := Nat.ofDigits_lt_base_pow_length (by norm_num : 1 < 2 ^ 8) hlilt
    simpa [hlilen] using this
  have hIch : chunks (2 ^ 8) (4 * q) (Nat.ofDigits (2 ^ 8) li) = li :=
    chunks_ofDigits' _ hlilen hlilt
  have hI16 : Nat.ofDigits (2 ^ 8) li < (2 ^ (2 * 8)) ^ (2 * q) := by
    have : ((2 : ℕ) ^ (2 * 8)) ^ (2 * q) = (2 ^ 8) ^ (4 * q) := by
      rw [← pow_mul, ← pow_mul]; congr 1; ring
    rw [this]; exact hIlt
  obtain ⟨hY1, hS1⟩ := up1_spec 8 (2 * q) 1 _ (by norm_num) (by norm_num) hI16
  have hY1' : up1 8 (2 * q) 1 (Nat.ofDigits (2 ^ 8) li) < (2 ^ (2 * 16)) ^ q := by
    have : ((2 : ℕ) ^ (2 * 16)) ^ q = (2 ^ (2 * 8)) ^ (2 * q) := by
      rw [← pow_mul, ← pow_mul]; congr 1; ring
    rw [this]; exact hY1
  obtain ⟨hY2, hS2⟩ := up1_spec 16 q 1 _ (by norm_num) (by norm_num) hY1'
  rw [show 2 * (2 * q) = 4 * q by ring, hIch] at hS1
  rw [show (2 : ℕ) ^ 16 = 2 ^ (2 * 8) by norm_num, hS1] at hS2
  simp only [mul_one, Nat.ofDigits_one] at hS2
  have hY2eq := ofDigits_chunks_of_lt hY2
  have hmod : up1 16 q 1 (up1 8 (2 * q) 1 (Nat.ofDigits (2 ^ 8) li)) % (2 ^ 32 - 1) =
      li.sum % (2 ^ 32 - 1) := by
    conv_lhs => rw [← hY2eq]
    rw [Nat.ofDigits_mod, show (2 : ℕ) ^ (2 * 16) % (2 ^ 32 - 1) = 1 by norm_num,
      Nat.ofDigits_one, hS2]
  have hsum : li.sum = 128 * l.count 1 := by rw [hli]; exact sum_ind l
  have hcl : l.count 1 ≤ 4 * q := by rw [← hlen]; exact List.count_le_length
  unfold cnt
  rw [hI, hmod, hsum, Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel_left _ (by norm_num)]

theorem count_digits : ∀ (m N : ℕ), N < 10 ^ m →
    (Nat.digits 10 N).count 1 = (chunks 10 m N).count 1 := by
  intro m
  induction m with
  | zero =>
    intro N hN
    have : N = 0 := by simpa using hN
    subst this
    simp [chunks]
  | succ m ih =>
    intro N hN
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · have := ih 0 (by positivity)
      simp only [chunks, Nat.zero_mod, Nat.zero_div]
      rw [List.count_cons_of_ne (by norm_num), ← this]
    · rw [Nat.digits_def' (by norm_num) hpos]
      simp only [chunks, List.count_cons]
      rw [ih (N / 10) (Nat.div_lt_of_lt_mul (by rw [pow_succ'] at hN; exact hN))]

/-- Untrusted: split every field of `w` bits (value `< D * D`) into two fields of `w / 2` bits. -/
def down1 (w m D P : ℕ) : ℕ :=
  P + (2 ^ (w / 2) - D) * (((P * (2 ^ (3 * (Nat.log2 D + 1)) / D + 1)) >>>
    (3 * (Nat.log2 D + 1))) &&& ((2 ^ (w - 3 * (Nat.log2 D + 1)) - 1) * ones w m))

def down : ℕ → ℕ → ℕ → ℕ
  | 0, _, P => P
  | j + 1, m, P => down j (2 * m) (down1 (8 * 2 ^ (j + 1)) m (10 ^ 2 ^ j) P)

/-- The checks and the count, given the packed digits `T` and the unverified byte vector `V`. -/
def c1c (J T V : ℕ) : Option ℕ :=
  if okDigits (2 ^ J) V && Nat.beq (up 11 0 (2 ^ (J - 11)) V) T then some (cnt (2 ^ (J - 2)) V)
  else none

def c1b (J T : ℕ) : Option ℕ := c1c J T (down 11 (2 ^ (J - 11)) T)

/-- Number of digits `1` of `N < 10^(2^J)`; the answer is only returned after the checks. -/
def c1 (J N : ℕ) : Option ℕ := c1b J (tree (8 * 2 ^ 11) 11 (J - 11) N)

theorem c1_spec (J N c : ℕ) (hJ : 11 ≤ J) (hJ17 : J ≤ 17) (hN : N < 10 ^ 2 ^ J)
    (h : c1 J N = some c) : (Nat.digits 10 N).count 1 = c := by
  unfold c1 c1b c1c at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true] at hcond
    obtain ⟨hok, hup⟩ := hcond
    have hup := Nat.eq_of_beq_eq_true hup
    simp only [Option.some.injEq] at h
    obtain ⟨V, hVdef⟩ : ∃ V, V = down 11 (2 ^ (J - 11)) (tree (8 * 2 ^ 11) 11 (J - 11) N) :=
      ⟨_, rfl⟩
    rw [← hVdef] at hok hup h
    obtain ⟨hV, hd⟩ := okDigits_spec (2 ^ J) V hok
    have e : 2 ^ 11 * 2 ^ (J - 11) = 2 ^ J := by rw [← pow_add, Nat.add_sub_cancel' hJ]
    have hV' : V < (2 ^ (8 * 2 ^ 0)) ^ (2 ^ 11 * 2 ^ (J - 11)) := by
      rw [e]; simpa using hV
    obtain ⟨_, hinv⟩ := up_spec 11 0 (2 ^ (J - 11)) V hV'
    rw [hup] at hinv
    have hNt : N < (10 ^ 2 ^ 11) ^ 2 ^ (J - 11) := by rw [← pow_mul, e]; exact hN
    have ht := tree_eq (8 * 2 ^ 11) 11 (J - 11) N hNt
    have hTc : chunks (2 ^ (8 * 2 ^ 11)) (2 ^ (J - 11)) (tree (8 * 2 ^ 11) 11 (J - 11) N) =
        chunks (10 ^ 2 ^ 11) (2 ^ (J - 11)) N := by
      rw [ht]
      exact chunks_ofDigits' _ (chunks_length _ _ _)
        (fun x hx => lt_trans (chunks_lt (Nat.pow_pos (by norm_num)) _ _ x hx) (ten_pow_lt 11))
    simp only [zero_add, pow_zero, pow_one, mul_one] at hinv
    rw [hTc, ofDigits_chunks_of_lt hNt, e] at hinv
    have hL : chunks 10 (2 ^ J) N = chunks (2 ^ 8) (2 ^ J) V := by
      rw [hinv]; exact chunks_ofDigits' _ (chunks_length _ _ _) hd
    have e4 : 4 * 2 ^ (J - 2) = 2 ^ J := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add,
        Nat.add_sub_cancel' (le_trans (by norm_num) hJ)]
    have hq : 128 * (4 * 2 ^ (J - 2)) < 2 ^ 32 - 1 := by
      rw [e4]
      have h17 : 128 * 2 ^ 17 < 2 ^ 32 - 1 := by norm_num
      exact lt_of_le_of_lt (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_right (by norm_num) hJ17)) h17
    have hc := cnt_spec (2 ^ (J - 2)) V (by rw [e4]; exact hV) (by rw [e4]; exact hd) hq
    rw [e4] at hc
    rw [count_digits (2 ^ J) N hN, hL, ← hc, h]
  · exact absurd h (by simp)

/-- Number of digits `1` of `N` (for `N < 10^(2^17)`); the capacity is a literal in each branch. -/
def cc (N : ℕ) : Option ℕ :=
  if Nat.blt N (10 ^ 2 ^ 11) then c1 11 N else if Nat.blt N (10 ^ 2 ^ 12) then c1 12 N
  else if Nat.blt N (10 ^ 2 ^ 13) then c1 13 N else if Nat.blt N (10 ^ 2 ^ 14) then c1 14 N
  else if Nat.blt N (10 ^ 2 ^ 15) then c1 15 N else if Nat.blt N (10 ^ 2 ^ 16) then c1 16 N
  else if Nat.blt N (10 ^ 2 ^ 17) then c1 17 N else none

theorem cc_spec (N c : ℕ) (h : cc N = some c) : (Nat.digits 10 N).count 1 = c := by
  unfold cc at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7
  · exact c1_spec 11 N c (by norm_num) (by norm_num) (by rwa [Nat.blt_eq] at h1) h
  · exact c1_spec 12 N c (by norm_num) (by norm_num) (by rwa [Nat.blt_eq] at h2) h
  · exact c1_spec 13 N c (by norm_num) (by norm_num) (by rwa [Nat.blt_eq] at h3) h
  · exact c1_spec 14 N c (by norm_num) (by norm_num) (by rwa [Nat.blt_eq] at h4) h
  · exact c1_spec 15 N c (by norm_num) (by norm_num) (by rwa [Nat.blt_eq] at h5) h
  · exact c1_spec 16 N c (by norm_num) (by norm_num) (by rwa [Nat.blt_eq] at h6) h
  · exact c1_spec 17 N c (by norm_num) (by norm_num) (by rwa [Nat.blt_eq] at h7) h


/-- The number of digits `1` of `k!` for `k < 27337`: 14 bits each, 1024 entries per block. -/
def CERT : List ℕ :=
  [0x3ec0ed03300e303740e9037c0d5034c0ea03f00ee03040ef03c40f303640e9039810003dc0d203740ef03bc0f303bc0f203800ef03680ef03c40cd03700e103bc0ea03ac0dd03f40cd03540eb03400dd03980e703240e303980f0041c0c803d80c403780ea03c00d403500ee03bc0e403840da03800ce034c0ed03140d6034c0e803a40dc03540f403900e903340dd03980f303500df032c0e702c40d003680d803800c603940e1034c0e203400c003340c603400d7035c0d0034c0c503440e003940d303a80d202f80bf03400ca03580d803680cb032c0c103200e8031c0c103540d302e00d603680e403300cc02e40a203180bd03400ba02e00c502d00c703400c903580c302e40d403080bb02ec0c903240c003140cf030c0bc034c0c602980b903600ce03400b503140c003680cf03340c003540cb02e00bc02840bc034c0b003000e602cc0af03000c002bc0dc02f40ac02cc0bd02b80b8028c0b003040ae02e80c202ec0b302c40ad02f40bf02d00b102c40ac02a00b702c00c302e80c502800c102d00a302f00b702b40ac02880ab02b40a202b80ac02bc0bb02b40b202a00a602b00be02880ac028c0bf028c0b102b009d030808e02c00a003180ab02f80ac023c0b402640bf02980af02a809c02b40ac028809702840a003040b102b00b302bc097026c09602bc0aa02b80b202280b3027c097027809f02980a00260098028408a02bc09302dc09602b4097025008e026009d023c08f025c09802880940284097024809702040ad02d409e028009a025009c022009402380950280094028c0950204089025c08b0230099027408401ec098027409102300900274098023c089023c099021c088028808b021c09302940830278091024c0970228090025c09502580950228087024808401e80a00264082026c08a01e00960200096023008501d808d025808f022808a020808b02240940218073021008701e4077022c07e020408f024c08f0204089024c079020008d0200086021007c01fc08401e4084022c07d02040a601d8070023008c01f807801f408b01dc07401ec073024007801d80740214079022008401e407901c407401e006b01d4081019807801f007601e80850190064019006f018807601d0073022806f01cc06f021808101c806c01b806c01b406d01f8060019006401d406401a806601f406f01a406f019406901b406a017806b019c06e017c06901c807001ac05d018c072019406a01a406501b406701a8068016c06701a805201c006d01ac05a01800550174062018806501a405b01bc06701b005c015c06b0190064019c068018806b018c05c018805f0148058018c05e014405b0188068016c04b017406a015c05f01780640158061015405601c004f017404a014c061014c05b014c05f017806001ac05f0134052014404501580560178052013804f015804e017006d014005b01240650148057010004f0158053010c047016404b010804c0170057014c05c0138050014005b01480500174049011004a016403b01400500128047012c046013804a0134040010004e011c04b012004a00ec04e00ec047014804f011405300fc037010c03f013005d0130045010404300f8037012404200e403c00d803c012003a0104049014003c00ec04d00d404200fc03800f804b011403f00d004500fc04600d403d00d403a00dc03700c803a00b805000e403700fc03000ec03a00ec02e010003900e804000ec03c010003c00d004600b003300f803700e402a00ec04600dc03900dc03700e4033010003b00b003600d002b00ac03400b003300d402e00b002f00bc03c00b803000d8039009403200b402c00e003100b403100d403b009c02d010403e00b002c00a802c00a402c00cc02b00c402a00e403300a002800b8021008402800a002b009402b00bc02e00a802700c8026009c028008c0280078023008802600a001d00b802a0094025009801a00a402100a4026009001f00980200084020006c02200b801a00d402100540250074018007801b005c01b0088020007001b0084012006401f006c01e0068020004c022006c017005801b008001d007001c00a801a006401c006001a005c01d007001900580160060016007c018006c0140028019006c016006c010007001400680180060013004c01800500150058014004000e005800b00380130040019006400e003c013004000d003c017004c013006800a00440120034011004c00b002c00d004000c002800f003c0060044009002000b004000d003000b003000e0038008003400f002800d0024008003c00b001c007002400d00400060018007002400b0020005001400c0024008000c008001800a001c00400140050008003002800700140040028004001c00600100060018006000c00700100040010002001c00500080030010004000c00300100010004002000c001000c000000000000040020000001000400000000000000000000400000000000004001,
   0x84c21608781fd086c2190818227085020708bc21c08041e50830222087421907a0209084c22a07c820b086022f08881e908941f7086020f08a4224080423808c422007f020b081c21407dc2030824205083c2050898223087822307b420108141f807fc21b084420a08a820b07dc20b08901f907981f907b421a082020f0770203088421d081c1f107fc20307ec213084c1eb08941fb07d0207078020d075821108141e807b41fe079021307d021307e81f907b8216083c1f9071020c07bc20207701f707d020207b820207c021507e41e008a821e07e01e907d01e207d421207b821307201f408601d307f81ff07b41db07d81eb07981d707a01e9077c1ea07d01f007a81fc07f81da073c1f607c41c807a41f1081c1ff07781e607dc1c207d01d2073c1cb07241d307e41ed07381dc07fc1dd07a81e307b41dc07681f9072c1f807581ce075c1d407981cf076c1be07b41d7077c1d8077c1e607541ea07501eb07701e506e01cf07d41e607081fa07a41e307401e107101cf06f01f7075c1e807f41bc07401c3073c1c8079c1e307541ed06f01cb07a81f307201d707301e106fc1c507481ff06dc1d807201d307301e207d81c807381c206d81f507841ad07901c2074c1cd06f41db07801eb07501cb06d41d8077818906d01be06ec1ce07041dc06cc1d307381d106e01b3071c1cf06ac1ae07a41e206e41ba07341e6072c1ba08341d507581b207201c906dc1a807041f007041c106e41a906ec1b907441ca075c1ba07141d306a01c507441b907441c106e01a406b81ae06bc1a106a41a1068c1aa06b81b5071c1b307141dc077419b07401ae06801a4069c18c06e41ae06f018a07041c206f81ae06e018706fc1df06701b606e419d06a419c06801e106881b706581ad076019906901a6068c1a106601a906d41a206601a805fc1d1066019b06e81a306b81b605c81a906c81aa068019e06d41a706cc1ac06341b406ac1b9068019c06e019106d01ad062017f068c19405b419906a819506201a406d0198071419b06201ab065817a068c1a805ec18f068c19805fc18c06241af06e41970670181059818a06c0193061018d065c182067c17506501a205b018306101a205f817d062c194065c185062017f06681860690180066417d065418905f419d068816d05dc178068819105d419005fc182066419405b019a0684175061419805fc17a05bc17605d41b405f419605ec17e061018705fc188069417705b817e060418b059c18f059419b06201800618186060016d057815105e818505e417105c017d05a816b061c168060015705b819e05d816305d417c065817005b817b05c0173060817f063416c062c18005fc18d0580175064417b05f416005881840614160054c17c05c018205ac174056416b05d417b06081750584166062016005fc180060015d05e81820570155062815e04f016f056c1480584162059816c05f4170055815d064016a059015a05a0173056418005c8176061015905a017605e814e056016005ac16f0578159057c149055017c05a812e05a8151057c1830568167059014d04f016204e813f0598147060814a050c155056816104d8154051c1470564147054c15a0578178056c158058414f054414f058015705b016905541450500167055815604ec16005a0150054015904d0150054814b053012e05b01520580140051014304c814c0588145055013f0588128054414504f41370500134052813704cc134052c140053813f04f414304f413304a415a059013e04d814c04dc13b057c13104c413f04f4137052815d050c12d048c16704a015204841560540154046c142052c12b04d0133052014b054413404a812b04e414a045412c04e015b04d412c04e013a050c128051412905141250504131049811a053812b04a012804c0132050014304c8133048c136049c1370550147048410a048811a051c11c050812a04e4138045c13e055012504a812704e4123045412404f412404dc11b04cc137042012904a413504b011a04e813004b411b04a0129048412e04c813004d411504d810004a4138042c138040010d04b412004c412903fc11e04ac13204cc11204cc12504881130470119047c11e03ec10e04901050464114045010a04941260444134042c12004a81210454112047c11d045411c047410f0460112042c12604b410c046812a04280f704680fa044411704a410d04100f6041c116041811e03d010e041410003d011f03c8100040c10403d80ea03e011904000fc044010d045410e045c11603fc10c045810f045410003f40fa04200f003e40fd03f010c03e40f703bc10d04000f60424105041c109042010b03c00f60430112043c11e03e80e703d4112042c10c042810403ec10704680f704180d00384106041010803c80fa03f410a03ec10603e00f103e80f203880f4041010b03d80f6040010d03a40e003cc0e704200d703b80f6038c0ee03c00e303a4103041c10403d00f704080ea,
   0xcfc3820d883740d2437b0dbc3900d3835a0d2037b0df43450d743850cd83420db838d0d5c3340ce035e0ca43560d4c3630cec3640d403720d0036c0e0c35b0cbc3240d283740d483320cf036d0cb43510d9c3350dc434b0d1432c0d003420cfc3760cd033f0d7c3510d203610cc834a0d503480ce435f0ccc34a0d343540dc83390d503360cb83430d383470d283220c6c32b0dd033f0d503390d1034e0cb835d0ce034f0d983310cd03160d203400d403410cd43260cf83320dc033e0cd03400cb03250ca83430cf83390cdc3260ce03120d4435d0d1434c0d083650cf83330c6c3150c043360d143830cac3290ca83330ca02f00d183360d1c3370cb03330c543260cec3310cc83370d183250cd831d0c3c33a0cbc3230c743030cf830c0cd42f20c583490c7c3160d803120c543440cb431d0c943340c7032a0c9832b0be033f0c3834e0c982f70c643370bfc2f90d643090c203030cbc3110c7432d0d943060d202d40c1c30b0c503310c702ce0c703170c782fb0c0c2fd0c0831b0d543240c2832f0ce03030c183400c483090c9030e0bf833e0bfc2ea0c5c2ed0c3c3030c3830c0bbc32f0b8830e0cc03330c502ec0be42ff0c243110c183220bf833f0bf82be0c283010b8c3060c883100bb42fe0bb43150c343280c0034c0c943020c4831b0c242fe0cb43160c483120bd430f0bc83050b8c2fe0bb432e0b082fa0c4c3160c002fb0bbc2fb0bc03040c102ee0c1030b0bd42e80c183040cc42de0c182fa0b142ee0bd42e00c543060bb82e10c143080c682f80b783070ba42cd0c0c3100b9c2d40bf82d10c202ee0c9c2ea0b202e00c182d50b4c2cc0b7c3030be82e20acc2ff0ba42ef0b582f10b702e50b2c2eb0b902b90ba430c0bdc2d50ac42c60bd02f20b682f90b9c2fe0b103040bfc2d10ad42e20bc02fd0b402ef0b7c2d20b7c2b30b882f80b6c2d80ba82f20b442ad0b802cd0b942cf0b5c3050bb030b0b042fb0b882a10ac42e20b4c2d90b902f30b782d50b742d70b8c2cb0b882e00b7c2d90b4c2cf0b2c2fc0b203040adc2d20b242e50af42cd0ba42ee0b242ef0b282ee0b742ab0b3c2ae0ba42e00b342ab0a9c2bf0b502a90b882b90b742e90ad02e20b582ac0b142d20b2c2bb0adc2980bc42ff0b9c2c90b002c10b642be0b882b50b582ba0b282ab0b702bd0b082ae0adc2980afc2ac0b042a80ad02d10abc2b90b202ab0b982d70b082de0b7c2b30b5027e0abc2960b702a20ac02b80a782ae0af82a20a682aa0b3c2a20b302e70a0c2ad0a342aa0ac42cb0a702c10a9c2bf0ac82bf0aec2be0a882a80b2029f0ae42bb0a7c2ce0aa82ce0ab029d0aa02850a8c2ad0a7c2b50b042ac0a702d80a842ad0ae826c0a102bd0a642a40b0c2bd0a642a60afc2b609f82920a7c2b50a5c2a80a4028b0af029a0ac827c0aa02a00a182a40a4429f0b702cd0af42940ad42ab09f02b00a902a70a982580aac29c0a682a20af42970a0828e0ae02bd0a1c2700abc2c30a3c25e0af02610a6c28c0af02950a6c2810a382960ab82ac0b182850a942af09982840a5c284099426b0a702af0b182b80a8028d09b02730a602ac0a582890a642710a1427a09a82750a242740a6429f0a582ae096029909bc28309b427d09e424c094c2820a302a90a4427509e02750a382a80a0028f0a282b30a082a409542830a6c28a09e427e09fc27d0a8426d09842940a1828009f02a009dc233094422b09e827a09b42990a0027509d425e08fc2770a0c2810a242860970282094c2660a1028a0a5429409f8277098027109dc27709a427c094028c09b025b09b827709a825a09bc261095c2730a9028109cc252098027509d828209d4256095428509bc293098428509cc25f09b8279090426e093c2720a48275096c24509ec2aa08fc2810a702820930274097425509b0272096c278099026f0a2c2510870251094027608a426908d423308f828308e826708dc26e099c25f09e025709b024e09f4242097825f090826708f426b091027a0a2825808b8237095826309302460a1c243091026308ac221097c28a092c25008f826109a427508b825f091826a094823708dc25f098c240090025108ec2490960232097027b08e423f089023e098024b08c0228089024f093c25c095824209c4245093022a08dc24908f026908c8267092825209482630954220091823a09c026208d8249091425009a424a092c23908b025d08a025208782480968239096423c08bc21a095c249090c23108f4224085425908f422e08b021d08dc22608c022c09842290868218090422f08c4240088421b08e021f087c23e088822d08dc244084826f08a424808b422b08681fc08b423a088c22607ac22e089c21908dc22f08ec21b091823e0918220090c21608c821e08bc22c07cc2370844223087c228084823508fc233081022d08781f508ac20f0914231095822e08a023b08581ff084c21c08b421d0884223083422708e825008cc2300894210081420a0838205,
   0x13484c713744ca130c4c612904c5123c48d135046b128847112c848512804ca13a049812604c112f8498125c490125047a130c4ce12004db12884bc12bc49c124c44f11f84aa11c44cd12504a91210488129c4b812544b3130046913084a612a84be12e849812684a612104a813344ac12384ac122447a12a049012344ce12544bf12484bc11144e612a84b4120848212884a212204a4134849210d049e122049111f44651200480128048f12e44a0129849312ec4a312b848912484b312f848c11c846d128c47611a8446126c48b1234483124846a1288488131047112fc4a7125846a128c45011d44a0119448312a845411ec489118c493119449f116447711b847a12ec4a7126c45011cc49211ac4b311fc47111d4463120c4541258465126449b126049213084a111a4491128046911b4481110048811104661214479118446d10c045611cc445118443b11b849812ac449117845e112845811cc46411e848f119847f11ec4a6122444f11cc46a117047c1168490113c44011b84a0118c44a116846311cc4be112c476121047111b44641148454117046310c043d11f8457117446d12b848110ec451110442211e047a110c435117c42e11184791094498115047510a046111b446810d444b123045d10e44491130424126446d113c42b114c47c108c4061028477125846b11c443f109044f11d044b116048e118c45f1250447114044a114044f117046e11544321130417118443a114846f119841a11d441c11344331114448119447510e0429113044210f042411d441f10d8447114443110a840d117444210d843110e43ec110843710dc4210fe8435110445310a043f10cc43e112046f108842b111844610d044f10e044410a4408112041a10544461080423105842510b441b10584411080439119444b10ec41610bc42a11c045f105445510c83e910d0448116c41f1094451113846b0fec43e111444210d8444102445110b840e113c445105c42c105c4250fa83ef111442c1094416108842710a44510fe8469108c3dc0fb04160fd0430107c40610bc402106441e104843610f0454107041510803f40fdc448106842e1114412101040e108c41510304320fbc3f9100840910c045510ac412103c435109842110243f110443fe0fb041a101c41310b0418107042f0f9840710503f410ec40b109043910803df0f8c3f2105041a108c3ec0fb83fc0fa84340f803ee0f1442f102c41d10083f90fd43ff0f6440410383dd0f983ce10383ea0fbc4150f90430103c4180fd03e00f543f210c03f310284090fdc3f40ff83cf107c4470f8440110343fa0f5040b0f9043b0f6c3e30f0c3f810403f20f703d510083ce0fd03f7103c3df0fa83cb0f903e710bc3eb10083f00f9c40e0f303d60f2c3dd0fc040710c43e20ff83eb112c3f80f883ea0f8c3e8108c3f30fcc40c0fc04310f803c70ea83bc0f2440210703db102042d0f1c3ce0ffc3cf0e503e7101c41f0f943ce0fa03d90f4c3c90f4c3d30f183f20ee83df0f404050e943d00f903d20f6440c0f883f00fe83f30f743c70fb83db104c3c50f4c3e40f303b40f903de0eec3db0f143d20f584030e843af0f943f00f2c3ae0f683d00f5c3c30f343cc0f7c3d50f004050fac3f40ed43cd0ec43cf0e403c40ea43cb0ec83b50f883c40e5c3b410103de0f7c3b40f4c3d20f083de0f203ab0fe43d60f0c3cd0f1c3c20f783f70f2839b0f543bc0de04020ff43a60edc3db0ef03be0f983c00f243cb0ee83e80f683ad0f743cd0e383bf0f003d90ed03d70e903a20f9c3dc0ebc3ca0e943830e803bb0f103db0edc3810f043bd0f3439310043bf0e7c39c0e483c60f103de0eb038e0f4c3ae0ed83850e743ae0f583c10dc439a0ed43ab0f043cd0f603be0e4c3b80eb43cb0ef438a0dd43c50efc3800ef439e0f403ce0f483810e1c39a0ea03c10f243ba0f103a80e243ba0ef83740e043840e6c3c00e343780df43b40e143bf0e5c36f0ef43760e6c3af0e943a20e803a70f0c37b0df03bb0dd43c30d943940e903ae0ea03b90dec3710e4c3740e9838d0e7439e0eb03a10e1037f0e403640e4837a0dec3d20e0c3ab0e1039a0eb037a0e1438b0e943b30e803a40ecc39b0e5c3950d743780d743690e3035a0e1c3720ee03910df03850e903740e5c3b50e5036e0d943c00e803660e6c39e0dfc3af0e503a70e6c3690d6835d0dc434a0e3836f0df03940e1436b0dc83990dec3780e3c3b70f6039c0df035b0e483850e3c37f0ddc3710d8c33d0e383540e283850e103530d8c39e0e083a30e2436d0d7c3590cac32d0e303840d4c3850e0438a0dc83660dec3630dd03640da83550e183b60d983650d8c3760e4038b0e1c38d0d8c38c0d643710de43540d843710dc03620db43460d0c3660d8c3670cf03890e083860e4c37a0ddc38a0d8033f0d003400d203750d0037f0e2c3540db036f0e103710d4c36e0d203350ca83620dd83870cf43710dd43450cdc3580e983410c603690d1434b,
   0x187c62d17e8612178c5dd17586041900600193061818305f617b860b18ac634183c5fe178c5f218905f717dc60217705e418105ed17c85ff18e45d718d85dc188c59f1794643186c615174c5ec18b063317e85cf18705d717685f016b05f71764615171c5a9181057917985f617546061740603175460216f45b717485e717b060d177861617f45e718285df18005fc17d85e516dc60217fc62617d85f917405d517805fc16fc5c217985e517bc62b17445f618a05c217d85e9182059d16bc5eb17b45fb17b85ce17a065117b85e618486001764619169c5c717045e017ac5e817505c117545d317ac5bb16ec5ff17545b4184c5c418585c718945b4170060916285e9170c5b618485ba16ec5e917405d917e857317a45d117485a2171c5b717605d4178060117b85a816745f9175c58417945d617705cd17985c818005c317b85b618385b8174c5ce1754601174459717585ca17a05a717b85d8178c6051778594172459316545e716ac58616a45c0171c5a217785c716d45eb16745a816b45c71778593171c56b176c60816b857717345dc17205d316a85b316dc59a179457117c458217305b816845b716505d6168458015d05ff16ac5ee17685ae164058616985e217d460d167858716a85ba165c5a416e05a916385eb16505ab16c05a216945d7160059317185cb161c598166858d173c5ad16f857f16585c6158c57f175c57916d455c164c5b5170c5bc174056017745df16845ca15d858f16c058c167c566166059c16d058017105a3167858e16645a216085c815a058916405a5167858d16c85a4171458016945a317105a61570570164c5ce16b059c16685be161c57115c45c0171057416445851568580160c59715c8560167c56316ac5be160454f16d45b8171c5a815b054615545b3167058417245a6159854f15ac5b014cc58a168059e16cc55816445a5162459b15ec5421538583159c59f16b45a71628565168858d15b458b15c854a165c558168458316d85cb16b459d14f857115c857c159056a158c56715d458b15fc56015e8570154451a15d0573151456b14e457815cc58915b858215c85a5157c54c162058215b457a159855d15f858615f4565171057915ec58f15e0565156853f150855b156056a15d8563159456615ac5431640553155c5aa149c568155856a15d056a154c58f15b4576163858d14ac55214e45391604567164c567163c57816f0568155c54f15b057d158855f157453915c851d1504569155457b156053413f855915c855c172455f155c580149452c14985471570551158c54914d855714c457a15ec527153c53f152453714e458914c853a150854715c054c14e853015e054115e0580157052914e4506163453e1594529143457c145c53615e458414c854f15f8520152852c151051b151c54f15b455514545791544599158c52814805411520536144452f157457e1460531143053f15e4535143c51114845361434537154c52d152850e14bc54714e0522149453715105331470506148c563144855b145852f157c535145c53a14fc537156c54314a05441470545146054614fc51715b857d1514526144854c14dc5281510567145451d14c05201528543148851814b052013d051b142452e14d450b148853c14fc53f14ec5231498545143055114dc4e9146c5221574520153452514084fe146c4f6146852614b04ef144851913f055313f04fe145851f1414511142854414dc54014c850c1480518148c52b153c4e714d852213f854c13e450714b4515149051314604fc152850f145c511144c50b144c51214644f513884f814f0519152851a13e051914444fa14f44ed14644f314f450912e44ee134450713d050a14704ed13e454914104f9140851b14844e512e050e13e453715284f2138c53513c8501153451613c450c14904ae13844dd13bc4f613c451913c84ec12c450e143050113384c113f44f012dc4fc13004f813c84c9149052213f04bb147052012cc4dc13e0508142851313e04c913e8500146052013604f2141c4f213984dc14b44f613e04e513f44e413744d613bc4f812404e713b84c613904e714344db144c4f412dc4dd13ec4fb14504b4137c4eb14fc51d14ac4d1128c4f113b850f13804c012a851e139c4c513084cb12fc4d712bc4d114644b912744ee13544ed13c84f8133c4fd12984d913c051e143c4eb12d84cd13e4502136c4f113b04c913484da130852412d44d5131852813cc4e3137c49712ec49213584c613e84b113984b9122c4a4141c4d713384e9130049313784b212c04c812504b512dc4a813c44db12584d611f84be137c4bf12dc4e0138049113484a3138c4eb1320514128c4c512f04b312b04db136850212cc4e412684e612404c1125c4a612384dd13544cb13344b112e44a5133848d13ac49f13ac4da132c4d412f04c2132849c12784a4138c4bd131c4de13104c812e44df13b84c312ec4d6119c4b612644ab1348479130c4f812d84ca12d44c7,
   0x1dc87ac1ea876b1f2078e1d0876c1d547681e1476d1c7073c1dc078d1df07751e887561dec7791d347991cc87301d987661da87691c387251dc87651cf47771de475e1e107301e887941dac7171cf47a11e0c7391dc87761d9873b1dec76d1db871d1bf87b01e6874d1c8c78d1e2c73d1d907221d687871d0477d1e4474b1d907401db87701dc47461e047281d5c7571d847c51e047921cf071e1db87171cc87711dc87671d287891dc074e1dc87291ce075b1e4c7241df475b1dac72e1dc47671c6076b1e1c7651cc87331d8c77a1cd072f1dc07511d387541c387011d4871a1e7473a1d687291ddc7881dc47651cf078d1d8875e1d487881cf876f1e387411dd47251d787601e4475d1cf47511bd477e1c306df1b6077d1c4874e1cb074c1d607951bf470e1df47281db47281d4470b1d9c73e1dac74e1c6c72e1c987311c646fa1c147401b9c7681c9075e1d046d91ca46d91d446fc1c947571bf06ec1d7c7151c307401ca87271b5c6c41d6071e1c9472e1cb472f1d8873e1ca87391c7872a1cf06fb1c107131d1c7351d406fb1ca06dd1c807151b0c7151c1471b1bf06e41c7c7281ce07121c787571c147511c506e11d3470b1cd86ef1c2872e1c746f41d747321d4c6e81b487461bf07471c0871a1c2c70d1d4074f1d646d51ca46da1b687081bac6f41c1c7561c7c7391d0075a1d987661c2c6d61c287211c8073f1c746fc1c447151c0c72e1bd07781c0c7101b786e41b8c72d1bbc6f81c207461bbc6fd1c4c6b31ae86d21ce87351b0471e1bbc6f51b707171bb872d1ca870d1b2c7591bec6d31bb87031bf46f51b006ed1d087171c947381c286ee1c2c70e1cb072a1d0c7011c3070c1b307381c186f61d406f01b886de1be46e91ac47041bec6ed1c786b11b646ce1b486ea1bc470e1c6c6de1bec69b1bec6e21afc72a1b2c7351c946e61ad06c51b6c6ce1b846b11c086e71ad86b51ba87091b647101c346ca1c046fe1c546af1c5c72e1a9869e1b206ae1b6c6b51c6c6e81ca46ef1b5c67f1bb06d61b8470c1cd47191b086c21c746bb1c3c6971b787071b406d11c146cf1a686c71c746dd1b286c61c2069c1b9c6f11bac6dd1c5868e1a7070a1cd472c1bcc6e11b2871b1bc86e41b006af1ab86ee1b106b41a386941b106651ad06b81be86f51bbc6ca1b3c7021be06ea1b746df1b446b61b086831b546f01b6c6a21ae06e41ac86661c3c71a1a8c6e51b046bf1a546e11ab86c11a546a01a946951ae86c91c4c6a21a5c6af1ae06911b9068a1a8c69f1b886a91a906de1b986dc1b4869c19ec6c61af46a41a806cb1a2469f1b7c6c31a786b91b206b51ac868b1b086e51a146a51acc6ca1be86771bb06b71b106b81b006801a846651c646af1ac86c91a246bc1b146b31ac86d51a806dd1ae46861a4066a1ab06dd1aa869a1aac69e1a586891b606701b606901a8c6a21a5c6cc19d86d51a386ef1a3465f1bb86a319d46651a046a11ad067d1a6068c19f86941af86881ab46ad19c86b319c46a319746871a186b01a106cf19b467b1ba86691a086cf1a106da197069d1a3c6d41ac46751a406af1a586b919cc6961a086a61a146a21a606a51a006671acc6a519b46cb19d068c1a8c6af1a3c6aa19446ac192466218f06a41a006831a7066319a868e1ab464b1a546bb1b006af19706981af065619d462f1ad468a196869a1a186431b686771a4867c19686be196c67f1a3866819fc6711a586881a546a41a0c65c19246751a4467b1a0467c1a1067f19f86651a9467e18c46e1194c68919d06891a7c66119dc65e19e465b1a28649196865a1a5466d1a7c64b1ac06791a3c6a719ac65719d8695192c625197867019ac6a919306651a00679191064918a468c195464f1a006cd1a8c69419f86501a20699199464c189c66b18e46591af062119f868e19b067c18b06751964660186864f19846781a3069d19c864318bc6581a7865419d463a196065818c466d198869a19c064a181863719cc62319ac64b19f861018ac64319cc69a195c645195462919286811950626187462c19886c218c866419b86301848645190463118e46551a38676195c69f19406621a446301a5868d190866d1888657181c62818f4623195467517a864418d864d19c8669193064318c4652197463a1994635194c667185c6171a2460d18b863518c0640188c623190466e18b861d1988632194c6031890634197c653180463217ec62318c05ff18fc62b18f863e186c6491830605191c61c18f065319286231970634186062b191062f17e866618645f118e45ec18f862f189066f184c60d18385fd18a862117c063019b063517d06291a04650184861817c860d1854645183463517e066f183460b180860d18b85ff19cc617185462a184460518045f617a05e8187860c182064b18a462017a45f1183061a17d863619a860517945fc181c68217c05f91890622198c5fd17c062218405fe184460f17a060c188864317f45b2173c60618d0617185060e,
   0x23048f123c48ee23bc8b622b88d623848af23b88ac233891623108b1244c8ab24648f822908bf236c8fa245890925648a422e88e124348a823548f423148cb24c88d824b8902231091722688fe238491b2488905233888a23508e521d88c222c08ab24088ba23748c623288e423e88c922fc88923688ee24dc87c22c88c023848c822d08a5221c8ae23b48b623d08d0223888c23209052300860225c92522888d822988a1236887d22048bf22f08bf22148c1224c94022f490121f88ba232090e23908c023cc8a1223c863234c8a92348892210c925239085b23ec8e2231c88f22b090322bc892215c883220886423988a321fc8f521d48ef226c89222e08a821988b9232c8c922548d022c485322e88b722d484d21cc8c423708a4229886c234c8c022fc8a0233890122408c722c88d422ec876235489c228090e23488c122f08ac217088821548ad22e08c0223c887223c87e2224851216c89022488ee2324874238c8c622e089a224c8d223a8898223885323b083d226c8eb216086021e4890229c899229c88a231087923e889b225c88b21b4861237c8bc22e886822b4839223c88822948c821a48b3228088f2278899217487621d889022b88bc2298882209c8b52144899225088e2258832226088222d0870224c8b52200892229888f21dc88d20d484a236c87e21ac8792310883222086821548aa228887221a886921a086922d881922bc87f22bc89d21c087e21d4871226889221c884a217c8c2238086c1fe48222184836222480d223c8a221b486b214c887212486b20a087222448452180859213c8472168864227c84420f084b206c865203880323448ab218487021e485b20fc84721b88522218897216c87421d87ec213880f2210865223886d207087e210085420c8896217085b1fc87d121cc837218c876225884222648b1224c89320ac86121fc87a2184867218486721f486222208a7220884120c0886217088c221c84721c484e20a48281ff0851210086d219486b20a085921448172158842212c826210887122088a92204848226084b215082b20f4832212883f218884a1fac8231fd883b20d085e214881a206c869219c84020ec83c209882c200889e20dc81d20fc83321a081f20f881821d8847208c7e620e484520c08391ff4850221c82d20e07f020347fd1ff08691f7c81121b0816207c84d200883a214883920dc8152124840202082820bc869210c88b22107ff20d881a204c823215484f211c81920a881021088111f2083221148451ff080620548261fd882d209084b20b083a207c83d1ef08232074846213882e209888d208c7c21f447e91f0880f1fd083320dc814215083f20c87f220208432008812204c807203886c20007ff1fe48251f0883d1fc483520087c622847e81f9c7f520dc8471f347ef21387ff1fa081220c085220447e9210c8192098844203080420a081820c883120387b92130832208c80b20f87d3212c83320787d1200c7f220907ec20247b81f4081c20b47bd2064831204c7ba2018843217881e20647e91fe086620647b31fb47f2209080120548211e648061fe87e61fa48151ea886c1fe48361fe47f11ff07dd1f2480c1e987cd20f47e71ff081820547db20b87a120207ea1f587f51edc82e1df08161ecc8041ec47fb1f0c81f203880920447f9209c7cd20ac7c51fd481e1f847f420987e21f187f41f587f91fd47d420947dc1fdc7e120007b01f1c7a01f947bd1f547fa1fa07ce1fc07c720047f71f607bc1f407ea1fa47ee1f207d020947d11f307e71eb07c921087df1fdc7bd20247dc1e2078f1f307d01f387db1fc88051f0c7ea1f307a220347aa20107971f7882a1e447ef20607f120547f51ef07ab205081e1e6c81c20387dc206879f1eb47701d447c81ffc7eb1e807f71f807c91efc7c81f3881d1d187ad1f5c7de1ed87f31ef47921f047de1eb07b01f687e61ef07d61f707ed1e9877f1f6c7d41df47871fe07c11ec47811fa87791e807df1d2c77f1eec7ab1e807ae1f3879e1e707bc1f3c7eb1e507be1dcc7d21ee87a51e187a81e407b71ecc7841e407e61e547b61f1c7f01e487be1e7076f1f2c7e41e847a41e9879d1f208011f1879d1e607921ebc7e51f747bd1d7c7841f0878b1f447d61f847b31e54791201479c1e947c11ed87b01df47921f507f51d907e21e4880e1d3073d1e3c7b91de47681e687c41e387e51ec878c1d7c7801e347971d347621eb07941f047c31e407c21ecc7591e3c7ad1e387bb1cb47621f2c78d1ed87611e6075a1d747a31ea87a71e647cc1e487dc1e8077b1e8074b1e887451ed47ab1dd47761eb877c1e007731e1079f1e647691d5474b1e147fe1de47a81d7c77b1e447bd1dd07a41ed077d1d8c77f1d8c7771ec87761eb476d1e5c7831d787591eb47741e4c7911e1078d1e4479d1e2077d1e5077a1d6078a1dd478a1d407521e087b41e787881e587381e207ec1eb07b21e3c7bc1d887701d2478a1da07981c7c7a51d80737,
   0x2a18a042998a762a28a0b29c0a562918a1d2954a2029b4a6329d0a352a94a3228b4a1d28bcab52978a8e2a40a902898a6628c0a4c2784a9b2884ab228f0a342940a182a68a6c2814a3d28b0a442938a692838a5829cca642a20a8b2a249e9295ca742948a1c2780a472774a912984a342878a592a389e22850a4929eca5128d89f5282ca5329909f12900a8627cca382870a132914a27297ca5628c49e82a58a502938a2f28fca09281ca552984a5f2988a33292ca2729c8a1427e8a0027f0a7b2848a3927cca3f28e8a58287ca722908a1b28d09fd2800a4f28d4a232814a47287ca2028109fb2890a3a291ca582970a152760a5f2904a1e296c9e328309f02828a5327e49c028c8aa2281ca3b28dca7528e0a022898a3028b4a7128b0a3e2938a2e28c0a7428dca172878a4c27c49cb2898a0c28d4a4f2874a342800a072868a7226e49ff29389d62850a3c2844a112794a50297ca47278c9d22858a0c280c9e1287ca2628a8a39284ca4729189ba26bca05283c9b428249e22844a2a28e0a5326909ee287ca33297c9de2810a122840a3628e89eb28a49f128c89b32690a0628909b027a4a3127649e12840a0c28989b427989f5285ca2426889d027809f128dc9f126f89e6279c9f126b09ef28b4a1e26d49a62800a0d26dca192708a0029489f427749df28d89e828949fe27a09f52710a0b27f8a0b28989d32770a0d2710a1227cc9dc27689f226a49d128089e527f8a0527b8a2a27309c8276c9b228c0a0d269c9b126c49c227249f3280c9e82648a0026a89be26b49f726d0a1624f8a0028649ff2748a1c25a09db27889ea26f89aa26dc9d8272c9ed26e49d427489e1270899f2888a02278c9b5274c99325dc9cf26fc97b268c9f0274099926cc9b427c49a526949a726249b02648a2d27709f026989c626a4a3126b0a0327409e826f09d827089e026e89fc275ca11261897d255ca00272499727089b927449ab26449b327289d3273ca1f26a09c7273497327f09c226849b5273c9ad27f09d527089c127149ae27889cb26449e626d09e226249902754978278096b277c96d26089e129289dc2714980271898b27649bc24789bf26a49d626cc9d726c89d52738988280098b258c9ef268497225bc96a277c9aa259499b26dc997279c91f27209ca25ec92d26d496b260898525cca1427709c826f497d26a49ed26d89dd26189e0275090a2720987257c94e26289e6264099a268094b25b8939252499326cc9bc269895526dc953267c94f25e899a264898d25c49a027409d225e49fb24f09b425fc99925c896f264c992270c992260895125f89ac274894f275c99426b89b8275098425f491c260c97c26fc91526cc9ba271495025e8955275098e25a4976264492e261c97725c49a826b099927089b325f0989273c9cf26789a3279899d250499325f495b253497b24fc9cc25109c526ec9bb265496c260c95d253498925f098b25989a8252c97c254c95d264c96726cc9bf252098c262898c24fc9b225889ab249099023ec91e24f49bc25b499427449472500992269498b250098b255893925b4974258096e254492f26a8986264492525f0938261893b25b097a23409a126d095123b097b260499e256c962245c9f324a897f25a094224ac978267c9af259895a25d096b25bc973253c94c2534963264094d25a498a258c95d250097825d0985251c97c255c948262093d24ec93025f89712474976240c9372538964236c97b253094225cc94a2584972250098a2644928250c9502508969241894d241c9842424959262491326388fa246092124b4906244899823e091823b092325149052574937249c95225dc8fd243c939254c97924c094c233c954243894f24608e223a88d0255498b2488945253c95624a893024b8940260493a24b492723f092f2514922245892624d891624bc961258890424d48fe2528952251c93e24d0968252c92e25e894e24788f52458915248495b24408e0239c960242896424d093a2414922242491f25b88a023f08ee2408902253494d242893b257c932252c94f25a895124c48ad247c927264093524a090f22dc94e257895e250093924489412434919247c8ef24748fa24c08ff23dc912254891e24a88e5247491e245c923248892922dc921240890124948ff248891d247c92224bc90d24188ba24208d723e88b0236890924388bf238c8bf23fc92024808fd23689522384907231c93a246c939258893925448f2244c8ea24d095b25208f325048ef23fc95c239091b243c96323748c8234c8c1241c93c23e08fd242c8bc249897d239c93824508df234c91123bc8f722988fc238893023948ea24bc904248c8cc23dc8e0234c8ce23b08f1249493c24888b4242893424808e9235490924608d622a88dc232c91d23248fa23cc8f8238095023d08d42520925233c91c242c8ec22cc90323c8893230c88d24cc91323188f8234c868244c8a9232c88a22d891423c48dc23d48db228c90923408ee,
   0x2ea0bbc3008c112f08bd22ee0b7f2f3cc052e04bf02df8be6306cbae2f24c242e4cbdd2f30bd92f0cbf73104b772f9cb64304cb862e70bcf2f30baa2f5cbaf2f80bb52ec0bd42de0bd62f78bc72fd8bb530dcbe32fc4c1f2da4bec2dfcb6e2d74b932e0cbfe2d88c182e64bb02e64b7a2ff0b422e48bc22eb0b3e2ff8c472e68bb12f10bb42ee8b662d28ba42fc4bcb2e4cbbe2df8bb82eccb7d2e64bad2e0cbbf2ee8bd82e48bad2eccb832e34be12dd0bd62e34bd22f88bb82ed4bf52d48bac2f90bb82d78bdc2e98bde2ebcbde2e30bc62fb8c0f2e64ba02d6cba12dacbbe2f64b8e2e34bd62dfcbc22e10b992d70b8a2f40b5f2d6cbcc2f84b632e38b8f2d2cbd72fdcbae2c28ba52da0b4e2e5cbd72ef8be72d10b8e2fb0bd72f08b602ebcb7c2e60bd32d90b632d84b7e2ef0b862ca4b552d78b3d2decb8a2e9cb9d2e70b542dc0b4f2ee8b372d94b992fe4ba92df4b8e2f8caf12da0bdd2e20b0e2da0b7b2d78b292d44b9b2e64b5c2dc8bad2e60bbb2dd4bd02eb4b442ebcbca2f98bd62dfcc182ed4bad2d30bb32e08b542c64af52d74b932d9cbd32e30bab2dccb862ed0b672f40ba22cc0b682d28b922ee4bb72cc8b352da0b7e2de8b782e24b1b2ef4b822e1cb622e3cb922da4b442c80b6f2ba4b2d2e70b8c2d18b312de8b372cecb8b2e40b932d6cb8a2e20b1b2e28b212e90bdb2d4cb6e2d18b3a2d88bb92d70b512ca4b682ddcb662df8b592d10b5a2c88b882d1cb662df4b7f2ef4b132e08b122ddcb392d04b842e08b262dd8b812d58b132db0b862e64b052c68bae2d20b4f2c54b1f2d04b6e2d78b5f2d30b3b2da8b332c98b142c2cb352cf8b4b2cd0b292d40b372be4b442be0b5b2c38b8c2c30b502d80b622bc0bdd2bfcb642d50b0a2d34b812e54b342ca8b302d08b212bd4b122c08b382bd4b142c90b2b2c1caa72d5cb362be4ba62d10ba32dd8b502c30b342ca4b3f2bfcb7c2d88b592cc0b3b2cb4b192cecb522d44b4f2c7cb672d30b262c74af22c88b412c0cb0e2d4cb2f2bc8b592c68b542cb4af72bacae42c5cb3c2c18b2b2c80b202d70ae22bb8b142dc8bba2c70b692d74b482bb4b672cf8b582c28b772c20b542c54b0a2c78b622c24b142d84b312b88aef2c90b1d2ce4b182d70aed2cfcb2c2b78b182b34ad22dbcb312c24b222cb0b172de8ad92bb8adf2c30af02ae4b2f2a90b002bc0afc2c18b612bf8aee2d1cb032ec0b252cdcb0e2cdcb092b90aed2cecb092c74b372c18af42c44af62d28aef2c6cafc2c90b152bccb012afcaf62cccb062b78aed2998b1a2c1cb0d2ca0af22aa0b252cdcb252c48b4a2b60af12c5cafa2dd8afd2c04b692afcb1c2d18b1d2c54b182cdcb562b20b172b3ca982b30b522b8cb162c6cb1a2ac0ad02d38b052c5cb402cf0af62c94b052b00af02b68b182d40af32c9cb1c2bf8ada2c64b112be4aaf2a3cae52d30b0a2cb4afe2b48aba2c30adf2b74ada2d24b0c2cb8b102be0ab92cb4aa42bccac02c34aa02b1cadb2bc4b152bf4ae22b74ad62b80b192b78ad62a84ac52b14b072a04a912c04b692b7caec2bd4a882c20ac72cbcb312ac0ab42cd8aad2b98a9e2ae8af52ba0ae92accaed2b40ac42c6cadb2b80ab72bacaf92cf8b282afcae52a98a812accaa52c4cabf2c30afd2c28a802b44af22af0a872b18ab82a78b012a30ab12c9ca872adcac42c08b172b80aea2a60ae82b40b192b7cb012a7cac22c8cacd2c44a642b7caab2b3cae22b6cac02b04ae32af4aee2b60ae62b84ac02a28a9329a4aef2bd8ade2b1cb1a2aa4a5d2b10a762bfca4929c8aec2a14ada2a44af729fcb042becaff2ad4aeb2adca6d2ab8a982c74a602b74b242be8add2c24af8299cad42af8acb2acca8529e8af22b98a8b2adca972a5ca912b30aab2aa8ab129acadd2b74a752aa8aa72ac4a792a30a7c2a78ac82a9cab52c08a822b30ab02a00a922b20b052a3caca29f8b4629a8aa32938a452ab0af029a0ae829c0b232ac0acf2bbcabe2a84af22a18a842a38a3a2a98aea2a1ca732a64a572ac0add29e8a902a8caac29a8a992ab0a292af0aad2a34aaa29f4a962a18a9a2a6cac32988a5e28e4a862a04a6f2a94a9e2a08a95298ca762ab4a7b29ecabf2a6ca6b29e0ad129f4a9b2a84a902b0ca632b18adc2a30a762960a7628a4a332a38a9828eca802a70a3329d8a662a28a882850aab295ca4f2a58ad02900a7f2830a5b2978a2b2b30a8428e8aca29a0acb2ac4ad12a1ca7f2acca6f29eca7f28aca4728eca3f2994ae82a18ae02ab0a892acca372858ad92abcab32b6ca962b0caac29a4a6f2998a9b292ca1d2a98aa629b4a3c2a00a642b1cabd2a10aa927f4a942924a3328e8aaa2898ab029c8a682924a1f29f0a7f28cca5229c8a8529e8a932858a462988a532924a5e287ca37295cad328a4a7f2aaca3a29aca242af4a7f2a00a8d2974a8e287ca7729aca8029b0a2e28fca8127d8a84290ca4e28b8a592ac8a1f2bcca5e29b8a1d293ca1d29b4a7528e8aa528c0a5c,
   0x3610d2f3574d5435acd3d34c8d46348cd6b33d8d8b34ccd673424d6f3384ce833fcd1a3564d553494d543570d183480cdf3304d473654d533510db733f4cea3500cd333c8d2c35d0d5234a0d4933d0d53364ccff3318d3833fcd8a33e4d1a33c8d593630cff34f0d33344cce23558d1033f0d833590d5f3470d473534d5f3548d493420cfc34c4d3d3478d3d3518d73350cd1d3584d183500d2e34e4d3b335cd2433ecd16354cd103408d4d3564cfd34ecd3b34c8d2d3418d423628d1035a4d003430d0c342cd423308d3932d8d3133fcd3033a8d2c3438d553460d0f3474d483474d023324cd73420d0a3548cf33374d2c33e8d17357ccf731d8d4335c8d3c350cd76341ccd734f4cf43464d1b3478d8f350ccf53438d2c35d0d0b331cd41334cd703360d5234dccce3380d2133e4d0334a0d2634a4cca34f8d14353cd043478ce63378c9d3410d2433b0cfb3364ce13330d1534f8d4332b8ccc34e4c9333a0d0f33e4c923400d00344cd063290d0133b4ce33350cff32ccceb3450cc434e4d743420ced32c4d103574cf6347cc4933acccf3320cc934a4cb5339ccf635a8ce233d0ca932a4cfa3498d013284d283388d15341cc9f32d0cd93400ce93320d203464cca33c4cef3584cec3320d5a3280cc8338ccd334a8d0d335ccf33390d133188cfd3330d6c3390cbf322ccb63404c9433f4d753340ceb3340cf133f4d383330c6032e0d093388cff334ccef320cce4327cc76346ccee342ccfd3670cc632bccb53248d253554ccd3334cc933c4cb13298cc23330ce73384cce3390cad340cccb3364cd73334ce43318cdd329cd2531b8c723344cea334ccde3348d18334cd0632a8c7732acccc33d4d0c3248d1b317cc973418c9b3388ccf3310c7a3310cd03248cf4348cce03388cbf3384c833248cd633b8cc932d0ce031b4ceb32d8cc93264cc9342cceb32cccf53240cc634d0cd63144cdc3314ccb3498c9a3238cd43314cfa31d8cd2330cc853248c9931f4cca3294cb2330cca43330cfc3424cf33164cd231c8ce73224cc83260ca632f0c6732e8c8d33d4cf431ccce432a8cdf3218c983454c8c32e8cb0340cc70336cd033188c4931f8c253248cbc32bcca131a0c6b3118c863294cbc3320d03311cca532ccca23204cb83158c90328cc6231ecce433a0cab3238c9a3140cd731e8ca83298c853350cae32f4ca43300c6830d0cb131bcccb315cc6432f0c8b318ccae3230c7e334ccbb3274c4332e8cd331b8c5b311cc9231d8cdb3330ccd3344cac31c0c1f3284cb7331ccb131b8cdc3250c9b3290ca53344cee32f8c3f3170cb631e4c893180c4631bcc743128c793268cb130c0cdb32b4c73310cc6c32ccc7b32accc03250c613368ca1312cc883298cc53170c8230d4c863180cba3188bf03030cb132b4c573158c65316cc26331ccb83144c9c3254c9e31a4c193164c1f3290c8b32a4d003138c903094cc8310cc883240c7932d8c3b30a0c8830fcc12313cc8e3148c6230d4c6f31d8c81302cc733220cb63190c2f31a0bfa3190caa3118c343180be3322cc2c30f4c6b315cc4932a8c4431bcc283108c603168c893278cfd3184c993178c372fe4c583148c403194c0332c8ccd319cc5730e8c413268c7d3258c393058c4d3240c2c30f0c0730b0c2431ecc2f328cc1f31b8c0e323cc86313cc803294c7b30dcc762fdcbdf2fa0c2a3278c2b30dcc6a32d4c823150c783234c623030c9b32d0c6f3124c1e30f0c423108c6231b8c27310cbe43074c263068c573138bde31e0c6630b8c37315cc803234c433040c293230c5c30bcc1a3160c1a3060c403174bf63070bc43118c57324cbee3040bdb2f64be331d8c8930c4c133074c51307cbfa319cc0f3074bfc3144c2430c4c7a3154c643090bf630ccc1b3044c2e3038bfd32a0be42fc8c262f94c2530ccc1d30c0bef311cc172fe4c483114c6c313cbe53274bea317cbdd302cc423110c3330acc0d3078c3630dcc583124c2730c8bde2f50c7030f0c373234c52308cc3430bcc4a3124c562fbcc243100bec2fd8bcb3138c252eccc0f2f3cbea30f8be030acc413040bdf3020c3a3080c2c309cc533010c6030f4bf33004c0e3180c5e2fd0bf230ecc133008c4330acc6f2f14bc93074bff3120c0d30ccbfd2fd8be23038bc23058c462f80c092ea8c152e34c552fdcc072ef0c3d302cc483090c152fccbe02f74c232f00c3d3050c2c30b4bec3060ba13084ba42fe8c242f84c3930a0bf82f78c112fb4bc42f5cbf330c4bf22e68bd63114bef3078bfa2fd0c113020bdb2f74bdf2f44c232de8b8d30bcbd22fe8bd82f90bd73044bec3138be53090c062efcc003024c152f08bda2e78c0d3138c2d2fc0bf72fccc0a2fb8c083054c482f88bed3040bb62e9cc0d2f28bda3050c152d58bff31c0bf52ef8bca2e80c012fb0c453048bbb2f88c153158c332f30c0b2f34be22fd4bd82f28bc02e0cc062fa0bf82ee8b9f2e74b932f88c1a2f2cb7c2ffcbd92f8cba72d80c052f58bf0,
   0x3b2ced53b88e913a74f133b80eeb3bd4ec43af4efb3bb8eb43cb0ebe3b10ee73cccf6c3c14e703b04ebb3b28eb13be4efd3af4f2c3b48e7f3abced53c70f0c39e8ef63a54ec73bf8ef03a48e9a3c10e563c60f073ab0ee03b1ce593b20eae3cb4e753a8cedc3be4e9c3c7ced93af8eb23cb4ed33a50ea839bce7c3b44ed63b84ebd39bce6f3bfcee33afce4239e0ee53a74e6b3a80e393ae4ecd3a04ed939a0ea23a2cea93ae0ea53a78ed13a98edf3ae8eaa3a30eac3bcce9e3af0eab3c78ed13a40ed73a70eae3924e283aecf0d3accedb3a9cee43978eb73b98ed639b4e4f3a88eae3a88e7939fcef839dce6839cce983adce843ca8e533ac4ec93b68ec4398ceb03b7ce883bd0e9b3a20ef93980e6f39dce873910ec13b08e6439a0ea838e4e423b0cec13868e2e38b8eb93a9ceaa3ac0e313a20e6b37f8eb53a98e7c39b0e733914eb23b64e8338d4ebe3ab0e2939d4e8f39d8e7f3a2ce5c3914e6238d8e733910ece3aa8ebf3a8ce833964e5c3adcee83ae4e7639dce523b00e8e3a20ea73768ead3a78e393a14e9d3a98ed63908e913a38ea43964e3a39d8e573a58ece3948e3d3b3cea73994e86395ce813a30e803b94e5939a4f063a60e403a24e5f3830e743970e933c28e573990e7738ace803bb8e713af8e6b39e4e90386cec039ece7a3a3ce493888eb83954e5039d8eb43934e4d3a70e7b38d8e943a5ced93a20e5b3898efc3978e8939f8e2d392cec339f4e323a8ce603940e1939ece653838e54388ce063978ed93a64e6d3904e783838e9b399ce723aa4e513a58e453a1ce493878e9738e4e6f396ce59385ce353920e6c3bc4e143964e2f39c0e4038e0de037d0e173940e6338b0eac39d8e4c38c8e7c3a74e473aa8eb138a4e3c38f0e313968e3137fce4438bce583848e6f36cce9e3968e7639b4df43800e953950e883a78e7237dce563954e5538a4e223954e743924e1c392cdea37bce233944e5d38f0e263a0ce2138f8e633890e0a3940e833908e30384ce9a3858e1f38c4e393928e29394ce12391cded3944e0d3854e6438a4e27396ce153950e8b37b8e983964ea83794e3c38e4df6387ce333930e74390ce273874e0a38cce1c390cd8f3994e3b39d8e1a38d4e103770e2c3aa0e4e38a4e083800e0d3748def390ce01396ce583978e1f3920e3e3928df13844e5e3784e203744de038d8e5f3668e24388cd91386ce073960dee373ce2b3764e2237c0e32387ce87385cdc4374ce1a3924dc2378ce3f3804df437bcdf637b4e4338b8dce378cdae3840e4d38d8e02374ce623934e3a3780df63968de5370ce1c3700e393814e0837c0d8a36c4de238c4e4b37dce6b375cda438e8e2338ece3f3814e113610e2e3900e1d3834e373800dd43880dda35e8dbc3718e3a37a8dba37ecdf739d4dcd3844dfc3820de13770df6389cdf83998e173764e1436c0d8f37f4e03383ce0c37a4d9738d8dae3768e2f36fce033728de43680de738d4dda3738e2e3864df23778dd038f8de0363ce4f3914dd3375cd7a36f8db837bcd903694de43894dc03758daf379cd823700dbc3624e113920de336f0dff36a4daa37b8df3395ce4b3780e2536d0dbb3670dca38b8d9a37b0dcb38a4dc53878d77372cdc93800d9936f4df437e8dac36bcdf5373ce133794e213708d933630de13674daf37d0d9636a8da5376cd943750da13874dc63790df9381cd1b38dcd5c37acdb03684d7c378cdaf35fcdce3704dcd3690d953880dc636ecd9836f8d7736e0dbb3758def37c8da73704e313534e0c3600da43704e033664dc037a4de136a0d913670d9336d0dc03558d953840dc936f4de03894dc035a0dad3618d82361cdc83640d4d3584d8534b8dd23578d7c37b0e093600d6337e8de93620dd03820da4360cdc8361cd6f3638dd837d0d9a3678d4835c0d313654d4e3530d9d36e8db837bcd9b3588d633754d873648dca35c4def3744dba37e8de53528de936c8dfb34e0d7d351cdab3780dc6379cdc0363cdbd35f0d6d34acd8a35f8dfd374cd8737f0d6c3644d973684d6736d4de43670d923554d8536dcdb335acda435acdc33630d9836d0d8b3668da335f8db53614d6736a0d923668d903648d423654d7a3554d9436e8dab3628dbc35acdc23648d8f34b4d703620d893720d7c357cdb83504d7835d4d7d3414d3d35b8dd83684d2b35c4d3a37d0d8236acd103514d2135c0d5c35acd43368cdbb3614d5c36f8d663580d8a3584d9b356cda535c8d493678db434e0d7337a8db3337cd90347cd9335d8d45368cd6535a0d98357cd493750d2f3598d373594d283594d4135b0d69352ccd23470d4135ccd8d360cd323608d393644d7034d0da2347cd653658d0236f4d903628d58364cd3e3530d0c35c4d9336bcd003608d98354cd5a36d8d923474d343474d743538d3a3598d4333d4d753498d3a3568d8d35d4d403608d643634cd633f0d6e32d0d793474d6534b0d233480dcb3554d3d344cd3d35f0d8934b4dad3564d0b352cd12,
   0x421505740d108c41b10d741d9052412d03c42c8fed40a104940690854269065406502a4355056406102f40c90593fc904e40c8ff0410d04442dd087418d01a40d504240d8fdf422d076413105640f0fae4175085422d04d41ad08141cd05742c50104135077422101541f901f4095059421508841c101640f905e3f0906540e5038439d08b4154fdc41d109a41b9034413907140d90113fc4ffd3fa505940f4fff42a905f41fcfee405d0534119005416502d40e105f40690034125039420d0ae3ed8fdf3f7d02140a902840b905141010703ff905c41ad0574154fd240ad0023fe90224119071406cfdb3fdd03f3fb90693f7101441a0fc04058ff740f50294070fe74058ff3408908340d502041dcff940e50433f590644194fbd40d50233f40ff9404500d3f5103a3f850233f28ff53ed90123fe50433fa8f604144fe13f1904c40690014018fce3ef901b3fd906b40e901a417d04d400d0774148fe0418cfd33f1901d403cff540a903240fcfcb3f41031408104b406901c4048fde406d023406d0343f8501740b4fe540ecfd0403cffa4064fc1400101e3e34fdf3edd0314064fef3f8cffd40950263fe5054405cfc240c4fb73facfb13f810063f80fdb3e5900740e102a3f0101c3fa0fde3e6cfd53f8101d3d89005406cfd540d904c3e10fb23fe0fe83ef4fa33f8901f408100d3e44fd74090ff93f4cfd73fe8fc940a0fb94034fe33f08fb53ded0393f1d05f3eb90343f6cfec3e350234114ffe4198fd14060fad3ee4fa53ff8ffb3d60f713ea10023f20f8f3f0cfed3f58f4b3f78fec3f38ffc3fd10193e9101a3f8907e4078fc73f0902f410d0133e80f733f54fe13f54ff83ee10054018f843e60fa93ef0fb340acf773e9902d3eacfc53d74f9f3f68f8f3f3100b4070fd240cd0053eb4fb84108fae40a4fae3eecf8f3ef0f7d3ed8f9e3ef8f603f5cfd23f6cf793f88fd23eacfd43f08f864088fa93f7cf984018f454028fcc40f8fd93f10f6c3fa4fa03f0d0163e04f6b3e14f7d3f4cff53f14f4f3dc8fbe3e6cfd43e18fa43de4fcc3f7cfc33f04f823e44fbf4050faf4000f143e5cf863e20f743f84f6a3edcf7e3e64fa13e44f994000fa93fe8fcc3ee4f743fd8fb33ee8ff83e98f413f14fd03d68fb83e0cfb13e94f683e58f9d3e14f423e54f553f3cf3e3f84fcc3d2cfd83df8fb33ef4f8f3d64f443de8fd93e18f3a3d9cfb13e5cf653de4f8b3fd90073d88f2a4018fe33fa0ffb3e6cf763c98fea3f84fb33f38f663e68f4d3e44f953e24f853f08fc43ddcf613d24fe33f8cfca3e4cf623d38f4e3df4f353da8f633dd8fae3cd0f813e40f503eb0fc53ee8f333de4f3d3e98fab3e44f813d74f613da0fa73ee8fc03efcf913dfcfac40b8f363e7cfde3e40fa23f58f123edcf453bc8f583e34f7a3d30fb63e7cf484050f983e1cfac3da4fa43da8fb03dc8f963e78f7d3ed4fd2401cf823eacee23d10f883e24f673dc0f723ea4f833d04f703e30fd03e5cf3b3c7cf693cecf993e6cf863cfcf5c3bbcf633cf0f263fa4f183f4cf593e84ff03c70ec73e94f503d84f193f20f2c3c7cf593dc4f2e3c14f8e3cfcf983e38f7c3db0f8e3c74f6f3e00f543e84f5b3cb4f643d24f793ca8efe3d2cf603ca4f4b3e2cf683d6cf083d30f133e04f723c40f543d54f6d3d4cf613d50f993ce4f3f3c8cf623d80f933ec0f353dd8f6c3e34f733d7cf5e3de8f443d18f5b3d9cfc43d4cf773d78fc43b84f313d68f543dbcf583dacf5b3d2cf743da4f393e2cf693e74f3a3c28f403b8cf563d50f213ec4f4c3d54fbe3ce8f593d88f253d74f143d48f863cb4ee83e3cf1d3ba4f483dd8f163c74f3f3d00eff3ba4f383c5cf783d8cfb33b90f583b58f3f3cc8f5e3c54f133bf8f243cf0f8a3bd8ec43c78f723cd4f2a3d00f3f3b28f0d3ca4f563d58f4c3c48f113ba8ee53ca4f1c3d70f3f3bc8f2a3ba8e8d3b78f603be4f503cb0f733d10f723bfcf1a3a10ee93d80f6f3bd8f2d3d18f7e3cbcf1a3c00f133ce8f143d60f913c9cef43b60ee13c60f7b3b54f263cb4f0b3bb8ec23ca8f223c50f133ad4e9e3da4f463cc8ec13ba8eb63c10eca3d50f713cc0f043c18f7a3d70ef63cf0fae3bf4f1f3d70e813becefb3de8ef73abcf563d1cf043e18f143bacee03a80f263bc4f3f3bacf003b3cef93b10ed73b78eeb3dd8ee43c84f1d3c70ed93e04e8b3aecefe3bc8f323be8f273dd8f273c28ef53c58f113ba8e8f3b0cf293af0f183c6cefa3c00edd3c40f113aaced63c5cf613c80f063c00ed33c40ee13ab0e8d3b60eda3c18ea73c04f193b60efb3a48ed93c48f263c48eb93ad0e9e3c94ef33de4ec43c50f0f3ac0f143a4cea93b6cebb3bfcf2f3c08f163bc8ed53cacf1639b4e753a58f493afcf133aecf213b30f2e3c08eef3b28ebd3b4ce8e3a8ceb03b00ed83b84f0d3b90ebe3bd0ee23994eee3b3ceb23c10ea03b5cf0d3d80f293aa8f1a3c1ceeb3bc4e903abce893af8ec53b10ee43c58eb93a80ea43b14ec53b54ee5,
   0x47d11c348f91d846891ca47611d9483d21147fd23547cd1d646711be48951e2488d22d473521547b91eb480118c474927e48a51d3476919a48a51dc47d91b247391b146ad26e46691bf47751d147991a045d517a46151d847f522045ad249463d1d346951a9470d1d547bd24d45611c045c926747cd20146211d248711ba463924147c51ba45791bd457922545051b0483d1a246b121146391bf484118048c117246cd19c47e91b245ad18e45ed138467d1a446711c0486d1d249a126b461d18445f519247611f146fd20a456921447c11c047d51aa47491db46a914f471d12a47051e14669141458917446451ba469118047cd16948951d247b51c0472914745ed18d45091c1470518c47bd1f045991eb46f515a46351c746711be46551fd46811c645b11fc44491e846ed16e462118a47a913747051e046d11b945791bc47011b846291f3455d1c545590e645991db45451b1459d0ec47351de455d1e046111bc466917b45191d0459110f460117244b91df45991804651199467915f44ad1d94535131458119c45ed19a46dd19d46c91d0450912b46d912c46e91784755190471d16947fd194471915946f9162484918a466d1d2468d19046ad1bd45e519844e518746811744725182452d19147091d346691c047351a946c519d46ed113446d14244f91a9449d15c467116445cd16346f116b461112446651814525175462514546b51c0463917443e910f4721186454d1e146851e148251434555162442513a44c514545e915e4771150445518c463d0c6458114e46611b246311a7465916046c119b44c915045e51cd44dd16f4511182460d100452517a44fd1594625186442911f43fd16a45a108f46590ea431914443a5154450514944a517e460115e45d511e43e91dd443914746e115042d90fe47b511345610f1441d12b449d16344f915a434518244311264415173461d145465d16d46a9148462114f44d912444150e8445914b454917244d5163466514d471d150488110f454d1b543d110c46d915142a916045d110a455519e43d913d450518844810d0431d14445bd15c43fd1534591118463512d43dd11444c5137447115a43e1152432d10e43e91164465156441511f45251a045e11aa424514a43f116b452115a45d90e4430512945ed0db45d918543890db44890a243fd0ab433d0ef43bd10e43550eb454512b44d10844389174437114a4535156430116a44610cc44e115743cd11d43151404305122447d12f45050c04399181435d10243f90f4446d0f144d91a2432512644950f644b90de43250f4421d17544a50fe45990d0446910043b5108455911042b913f439911b458d14544dd0d445890dd47210a943a10c344e511244f5135455d0e545250ce475510643650d643690a94319102452114344dd12d43ad10744710e5447d13944e10fd436d0a342a910443011034231167426918444f912f44510cf437d12242e507242d10ca42c510643a1095450110e43310e044450e544fd0c244710f642cd15a43d911043f10d643bd129439111242f90bc424d0f842a50b74401099433112243350de41dd119451d0bd42e50d4431d133436d0f3432d0f343810aa43690b4432d11f445115845b909e44850c1451511942a913f439512743890de425512e43cd0ff441d13244bd09f422d0c542150af432d0cf4509100440d0d744f50e942a10dc4351109425d0c243f1150431106942a90fa438911d432909543510fc43ad0f043a114d450911843a10dd41dd12443390ff427d0f742850b4424511f43190ef420d0a6446d071424d143414d09e42c513f43b10a34059059421d0ca42010e7438912242910c543d5063422d09341f10bc417113142b106d446d10c42d5173429907444310bb41310bd42e50b642a10c541d9056426105a41350ec44ad08341d504d43090c142c90af43fd0e042b10b242c906e439509b42410cb42c509e42650c4435d0c542a50af43710c64159092417d0e944290a741f906141c90ce41a905041ed0cc427508743350c642050ee418908542ed08842150d040ad09643210d142d10a642c507241610e9426d06e40a10d841890ce421909b423506d421509443510634269095423d056420907e4195066419907d43290484221089418905b40e109041e50c6440d08f42c907143d101c41d1053429506143f105642850c84261048430d095428d0a7420d0c541590d8411d05241b10f441fd0434115085414d0aa42a907141310b842ed0983f8511543b5072421103b41b108640650fd42cd07943bd0c04150ff4417505f416d08443390dd41c500d431112241c10a5402d01b440106441090bc40a1000401d06e4165045411104c419505840950af418d03a412d0154224fe74188ff2432906a40b50454165093423906441ed087438900741dcfef4181046415902b412508a439d098408108a411902f4100fea4164fd740dd0b240b504a42a103b422503041090ac414909240b908040c9004,
   0x4f993ca4e6539d4e553514e4d3074e8d35a4f8d35a4d8130a4dd13cf509d3514e8133f4d9d3834d393d14e593c84e1d3774dd53744cbd3054d2531d4e553504d9933c4d4932b4dcd3634d793274e653e24b9933f4de93924df132e4cbd35d4f0537e4e3939b4d5d3034f413704bf13a54d913354c913644dad2ca4e8d31e4d0934c4b5130f50093a34cfd3aa4c1533c4cfd3264cc13a34ad535e4c9534a4ca12be4e3d3b14d9d3084cf93434c513654d753544d113ae4db537a4f2137f4e1d3784dd93114e813a34e6d38d4d852fd4b7536e4bc531d4c613d04ec136e4c493724d4d36c4d0d3534c5132e4ca53334dd93684e0d31c4d653c94bd53954d8535a4c6d3934bf53594cc53c44c3d3174d2131f4c913754b6533a4b013564ce93094d6d37e4d253554c653264ba12d84cc937d4cc12d84d053aa4d693344bed3454d492cd4d1d29d4ca53db4e213374c292f44aa93954ba935f4c5d2eb4aed3a74f2d30f4d813434b892d84d3933e4d393344ae53984c8d3604aa53584ae52dc49bd3524c493294cc92ad4b513474db932c4c152894df134c4ecd38f4b4d3124ccd31a4c3931e4d352ff4c292a94b212d44d052ef4b7d3454a5533a4b5d38a4c193154a353724bf12e14cd134a4ae12e24d312b84c313314da132e4b013214c3530d4a352a14cd53014cb931d4ad536f4efd2ca4db52ef4ac52cc4c153634bed2fa4bc53834e312e84b7d2d64b1d2d64cf93124f453634be12c24bcd3084add2a54ba93164bad3654d152a44bad2f74b2534b4aa533f4c793994c392ed4d352f749dd2f74b792944c2d3094bc52b44b392ea4c4d2ec4b693454c052b74ce12ec4a892f04af934b4c5933e4ce12db4af12c54c352cd4b293354c412d04ca532c49d12cd4a292cd4bed2e34c353224d9d2ad4b212ff4ba529c4b7d30e4d7d2a24ba53184d3527b4c253244bdd2ed4abd2e24aad2d44ab129d4aa92ba4c5d30f4b5d2864b912da49053184ba92bf4c7d2f94be12574ba533c4b612d44c592fd49553284b592b04bbd3404c153104af93064c812b44ce52884c992944b2d2d14cb52e8499d3204c092994bb12cf4ac12334c5d26e4bd12a64bbd30d49ed2544b6929b4a4d2ff4aa92804ab52d14a1527f4c3929849e12bb4ba91ed4c7527b4a9d25e4ae53174a612544a292b14b992854d7d2904bd13434a7525b4a1d2c24a712cb4a052dc4a7d2d34ce52e04bc52f14a592d84a8930849d5273494d270492d2c54b892ec49d52b34ca12a24b612834a152464b7925a4ad92974b552c34be529949652fd4ab52be4d412d849952734b4d2c44acd23149e92764c0d2894bb52e44bad2c749f12974ae12104bf12c14af92de4a4125e4a3d2974a492aa4a8d2864a1d29549892b24a2925a4bb128d49f927849ed29748ed22c4aa524d498525648c12d9499d26f4af1260499d21b49652914b252744a112f14a112834abd29849d121f48712734a4927a4a6122c496d2c049b92d34a2d24348352754ab12964a612da4aa925248c12bc4b192a74ac929849592cc49692bb4b1128f4a4930546912f64ae92a049cd2924a6d2c44a152044ab125d4a1d28448b12314aa5228485128d4bc124e4aed27549e926849bd25d497527b4b952b54b35299489d2b54aa926349692414b452c3493928e49e924749dd282490529f4a4922a49d128e4b6929e4b052764869266480d2da4b1923448d126248ed26b485d289494127b4c191e04a25248493122c4a4927f4ac1245491d21049d1260498122e496929d49fd27f49692a14a4521b48dd265493d21c493129449e12834a151b748d529c49c125c4b0528c49012a049592214a8527e4af925a4a012a0487d23e48c92724b152554bcd27c49412a749012444a051e94ab52274a5527a46b11e349a11e9492127749811d9493929d48d52484a0525a4a4925246e51f5486521349ad22349253274b691e2477525b498921447a923347cd1e148591e7475118c49e52a9480d19c49f9273476d2354a9126848c51fc49391934941222488526547dd215494920e48b12444b1d1f548691db491d25a49691f5491d1da49211f246ed1d2486d25b48a927b4a4d23048411ec495d229475d1af472925247e124b484125f47f122348d1242495d2b847a526f47f5255475521849cd20048911da475125a477d208482d1d249c922f47ed22848a529248b91e249a92224a151be47e120d482121848c5227485d26a498521b482524748a9255481d1e348611ad46bd26347d11414741213466d17b486122a475520047751fc49251d747611f746e91cc48ed19e48351f44845204460120946bd215497d1aa46fd23a48e51ef478122646f51d247891aa476d27f46e91ab47f5259470d1de46a129047a5232476920247d51e247d123b48491f5490926547e51ae47b51cb4609246482522748d51cf492926d48c521747a522347911a1481d22348f91db489d20b46c1206460d1fc484d1e147f91b546251ff4715172471d19c,
   0x546558d556d4d253c5533542d4f5554d4b75339500542d4b855e14a453b9510524149a525d58c53fd515544550f538548553c948553e551e52ad4af54014fd53a14b353055be54a54e7541d51455a9536543d4c053015225441530528154d53755185309509535554754a54cb54854eb50354ba54154e353094ef52b153e54154b0548151e55114dd52b949254cd553527d4c0514d4cd537151b54894c655854c3542d54e53c14fc5409510521d52b54794d353b544e556d4d453d94c2539d4ce53ad4d452bd4ab531954e51bd4f355314db51c146c51a945f541d4bd53f54b253014f8529d4dd511147f5209543525948953e5473532550352c9514549141b51d94f351ad4bc52b948d5379503532d4a9534948c5409513543d49e53d94bb54c9474531546252f94f852114c5539d4e153994a751954e4518556652a14ec52f94e253794e7534948151e148f51e94d352ed44a52e949b534549e523d512538552252b94e752d146251754ca53f148552ad4d852c14b553a14a952e54d9519d4ec52194ef525149d52794a45315567508153250654c453d141053a148752494c351ad524512d47251fd4c7514d48153454b351a1508539148c4ff14a652e14c153454d752e94945059452548144252914cb52a54d1515147953e14cf526949752654dd52954a5511548c50d554053214f951894d5525d4bc53114c3533d47c5305439520143c51a144651c145e534144852f14c753494d5532945253e14b3511543850e14be51654a653b1418516548a51994f2518d47c52594e253394dd51f542c51e546a51b144051cd43a506944b4ff550a5395429513142d511946851f94a051814c251ed4494f954d6502940e50d14a351ed472505543951914b2523d40e511d48e5225455503d46f50bd44052254a4513541154294be519549650e5463531544452314004e8146c51b141952713fb4fe542f50c940e5249471512d458518544b51f53f84ff5497506d47351b54c851e14c34f814c6538149a5085451516144b5109449513546752b9453510140751194345085464519149b543d41551394aa501945751ed49f5151435516d42f518549f515544251d940b517541c504d4a6507943050f945050094ae500148c507944052353dd50fd45a512548751854434f0d45452753b951e93fa50a53bf52394414f81499505944851a9426510543150c1451511d46250053d653ad42c5039421511d40f50313f7528144a4e953e251953fe4f3547750a543f4fa13b7503946250894544fb544f515142950e13de51854715131444503542f4f8941c520d40f505945e4f9d3b5501d437518146450a53ee517540851f542952c93d84ff540e50793e0518d4144fd9404502147650c94924f453da51694284ff54944fdd3ee4f854554f7d3f950514094fb542f52ad4054f313ec5119435504944e4f693ef523143950c938b51d1443503d43f51053cb51654284fc13f94f3538b4fe946c50bd3d350c14444f7d3d04f513fb505141851d93ff4ed54524ed541250c149851814204f493af50653f34fd144a4e854384fc543b4fb54654fcd40c510d3fb4fed42750f139b50413d550f13c74f9543a51453d44f5148a50494314fbd4904efd3bb4f2d3b451d53bd50213e150bd3de4e1541b4ef538e50554024f9940550753fe4ee540d50e53e450e540252213964f993cc5125419504138b51a93994fb140c4f49344508d3ae51593d150c53f3502d41751f14004f113f64fd13f14f113fc4f8541a51293f04d8542e4f613d74dfd3c74fc93fc4f6544e50413ed4e7d45d4ec54214f1d3e14fb139c4f153bd4f213864f514544e1d3934dad4094f353df503d3ef4ed9385505d3db51453b14e2941a4e593f64eb93e64e4d3d14f953bf4e9135e4e6143e4fe94084e653cf4f513454fe941651713b4501935750914454e053704e5d3fd4e513cc4ea131b4ef93b2506d3944d753fb4df13984f853ca4f353684f6139b504d37f4db135a4eed40b4e793464f413aa4f4d3574ec13fe4ef93d24f8d3754f4d4b44e413c14f11337500d3a0517d39d4d293f54f113fa4d493524f113ab4fed3a64e5d3814f213ac4f353c74d813484f6d3874fc13824dc13d84dd9398501d3cd4d5d3bd4e5530d4e493cc4e353ac4f9d3c84fe53474d753a44fed3fa4dbd3a64f613c74ecd3b74ea13e14e313a84db93d24fc13904e4d3b550953184ead43a51b53924eb53b74e4d3974bbd3cc4e0d33d4efd3674ccd3e34c1d39b4df13f34d7d3a64e694064c6d3cc4f8d3aa4e25397500535f4f1132e4ef137c4e8d3734e4535a4c3d3884e2d38c4e213534e053744e7d3c64f1d3684eed39d4ed53864e013844ead3f14dad3a34f293884fe138d50d93984f353a14f813e14d153464e753b24cf53844e893644de13994d2533d4ce535a4ccd3154d0d3294e593424fb53724ded3734e7d36d4d2d39a4d8d3a84b6d3e94e313894dbd3874e153704ed936c4e2536d4e7d39e4e653d9,
   0x59bd6445a9d6a85b1571958cd6715bf970958ed6f55b4164b5aad69c5b8168e5aed6a8599d6845a796b25a6168a5cb56f95a2563d5ba16a95b2569b5a9964d59c165e5c796105dbd641598d6c25a5d6465aa16c65bf96245ab569d5ba962c5a296475b8968b5b4960c582564e59556a159916445b7568559956b15b457025ae96695a5d6e15b3165d5b8165a598d6915a8d6cc594566c5a9167158295fe5bd16ab5a696a85a555fb57fd68a5ab563059d56b859416b35bb169659fd6dc58495e259956535a3d6465a3d6a9584566a5aa565f57455c358c165b57e16d65835689590d67859b169659a561e58b16b759c969e5851682595d6dd585d62559bd5bb59295f059416db594d61b58915b957fd67059cd64156f965b596d6405a4568059356cd59b166859016575b556af58b15f1587564d5a1960959c965a594d6625af16a75a515ed59ed60659c168559ed61d59bd63b5789667591d6c25b8d69d57c15b55879621592165a58cd65b591561956f56b259915c958fd679567d612578963e5a716745a3d60358bd64959ad6095a1d6b659156065881690587166557fd62758b1687598966158f165b5a8d635589d67a57f9603586d6865a496b257dd63c59bd62258095c858a160958cd62a588162258e15d3568165c58996665725661580964257f961d589169e59fd5f257e95b657a5659584561c58dd63557ad605582163456dd5f957cd62a59f563957f95a05951609576956c578162a58e95cb597d67d59456a7586964658155b55aad5e358b963056ed59158995f3585561859155d9584163756d55fb57d162059a95de59e160858816105a69637583967e572566a5ae95c857d56665a415ea59855de599566859ad594581d58858015d158055f056d15dc55ad67657cd614591163858d95c259095c756ed60257b95e2584566757995fb57dd61f58515ee593962a58a559957715b25a455d857495ac57955cb5a1d561565d62559f15d8582d59e58cd59a5751617575d633577962857e55b457e95a85855601571162f560965157f95b658d55c55689614576151f56cd61c58ed5cb5595617586563658355f755e5616569d5b157b15d2580d63458d5586597d5c2567566156a15e159a15c656895d555fd5cb56495d35a6962157055e757095cc57495ba56915f758c95eb574563456a55b658695cd56855ae586958557f1607570d5a2573958a58795cf56a959c58ed61f55d55f857a95b3570d5fc56855f457b959b57ad57157a557a592d59458595c558d95e358255cf576d4fe58c9587585555257795e957315cc56cd5e1577163e575d57a58415c658b55ce582958057cd64756c95f1557957657b95fc55c957f55ad59f576958755e15e9568564d56a55c356215c156a55b655ad563596154a54dd58a55995d757f957c56c95b1566959a583d579553957555f154f567958256415a7578556e571d603572159456795a256895fb56d957a553d5d058695ed55515a357b960253c956c562160558d95c4578d584575151b55ed5ed55d55fe55a15d2566d5a6572d61956e15d75531598555559857515cf5501557552d5c65659596567d56054fd565575150f55315a455e55d055315c854e15e4556158a563951c56b5560569d57a56b953256496195745558557d541561958e573d5c5558d567581d5bc55a95a155815e956a95a054715a0566d5b6565d5e3549d5dc559159c558158755615b556b95a95459559547957054855805525523550d561570957656e94b9564955f542554e56ad4f4565959354e95d0548154c570554355ed50a55ed51656d55b756355b457594eb56094fa561953554714fb55a1579561d57655d951c5619549563554c560153e56a95a857815b7538d5ae55715a95525572565d58956155e054b1578550156953f9531558d56a56895675421560578157b55915c3566d4ce568158c537d51e562d5ce55ad5c254254ed575d55256254e154f156057a55ca555d58b55fd52d568152657195bd545d4f252dd53454cd50f56594e154b959055e156352615e5551951455ed59b55d94e4557954654bd59554d955d548152c546d50d56e156456ed4fc55c14d1559154154c555d558d50b55d94ed55315085669572551d50452f555956a558e55215aa559150f5495553549951d55595d0561d514576950e540550f55454ec54fd59353e94bf55dd527556d4f355ad50d5589512552156355e15c655cd51354555725569528542d50954fd4fc55ed537532d56056015a354114e7544557f54d150b559152e56b14ff5481539551158d540d505556d53053e5560544953653414e0550d4ff55e94f7563d54354e54e5535952453e94e353ed4c0549d4cc53a94e8542155554b955e5591563538d4f654c9595548153e54554d254f54f8535152c546550454d14d3563d5385611573531556554d151e55894c554f94cd543550452f9466530957954914b954a557b537952a541150754f555f53e551d53f94d6,
   0x5ee17d9611d83862458a360797c061717fa635d7d36281819613d7585fcd81361257ae5f617da5d2980b60e97bb60f980e617d820620d80a615d84560418085e7581b5f658155ee980760a980e5eb982362fd8235f057f45f7581a5f997c860317d8611d8375ee9832622d8965fc1817621d82c6285824607178c601d7dc5f0d7ad5e1980762c979f5ef97d65f397c360ed79c611d8265fd180260298665f7d83560c5841605d80b5fc978b615977f61c17be61098005f017f960bd82e60217fa5fa5880602182f5eb57a85e857b55eed8535da17f7606d82e5b8d849602d7d55f45875600d7b861618045f557e55fa98525de980a5e7d7635ee584c61597f35f097745fb97e35fed8905ed17955cd17c16021804608982961557e85f9978a5d697c25f417e660a98655ef578e5f117f0607176d5fd57d05f2d7a762b981b5f157f35ea179e5ef97405eb17ca5c617f25f1582f614d7b8607184b5f8579761b57b05eed7605eed86360c585260557bd5fed7725ec58255f057e75e717ac5fa98c05fa96fd5eb57b85f218495f6d7b95d6d79a5f197c8607d7695e798175f257df5f5d7f060157a85f057e95f917f45d697e0602d78d5ead7af5d017475e6d7785ff17e75f597685edd74a5f297ee5f057bf5da97595c917225e898015e21835606573f5dbd7d55f518255e657875eed8155f8179f60c17bb5e197c25e8d71d61ad7b45f317ac5f197c8602577e5f6981e5d3d7d360717d35e317d85e957515c7579d5e397dc5fb57a45f5d7885d157ec5e6d7e65dc57a25e517f55fa585e5e257b35efd75e5f7d75d5e1975961897365d497825fbd8105f057185ec17315ea978d5e6d7e260818085e757805d1d7275dd17cc5d6d7cb5e718015e7d7465ead7f35dcd7d55f717eb5fb17ef5d9572c5ee17a95c598275df17a25ebd78c5e7576b5d297135f057fc5d3d7d660b17425ecd7735bbd7b95e5186b60157705b3d77e610d7c15e4d7745ed577e5db97955d797cb5c857745db571c5ef97e65f057e8608575f5ddd7975de17665f8573a5e997b95e997705c957635e917515cfd7385dc57925d417875d7175a5e917475ecd6e95d6975e5e297b35df57215db57305cd179b5cc575160457765cdd7515b2976e5eb974e5d917a15f1d7c35e557b15d997435e657625dd973e5e157375d9d7635d357c35f7d7355e9d7095b117a35cb575b5f917705ef575f5eb576e5c5177c5e9177d5cdd7bb5da179e5c657815d457555f5574f5ec17445dcd7655e017785d7d7f45d357865d457685b797735bbd72f5c4175c5e656d95c0578e5e2d7065f0d7f35e7578e5d096d75ca57d05dcd7a35e4971b5d217b25dc57345d9571d5da176e5f097405d4d7885cad7df5c757965f017135e197af5e717a65e4d6d45b397205de56fc5e957275e1d7385cc97815c297bf5c257905c556dc5d4973c5ebd6eb5dcd7875bed7645cc573d606d72a5d597455da17115ce17765c957b15d857895cdd7665f8d7315cf17375bc97685b616e55e157785dc572d5d9572a5f297565bd96f55d7172b5b8d65d5cbd6ca5d718085c217345ca57315b4d6fc5cfd6cd5d5973a5cc56565df17d05af576c5d1576e5c116f65b3d7665e197715c1d7715b9d7235e257905d256e75bcd7085ba972f5c317125c1173c5e0d6d55d5178a5e556de5cad6d75c357105c3972b5d456a75cf57bb5bc97475de16b25ba96cf5d3172d5e1170c5b257a25cad74d5b957575c3d75d5b516de5b6d7655b297155c7d7045aa97495c716ec5b696645a1d6b55af976359dd7335d6d71b5b956a05dc96ce5df97595d6971a5b757365c516c95cc971e5c917515d896c65c317255cb17575a7d74e5bcd67c5d0d72f5b9d6cb5c157395c256745bdd7075aa16b75c596d95acd6dd5c9d6d25ca96d45c956df5cb96e95cc16f95b4d6745b496ef5bbd6fd5c296df5bed6bc5af16be5b697265b497325b856325ae16f65ab170b5d3570359d96eb5be56e55aed69b5e916d05d9d6ab5d3d7275db56b259d16de5d4970659997065a196c35c356f359a56b9585d6dc5bbd7565c817315b096965bb971a5b4d6175ae96bd5b496b15cbd7375b8569759156ec590d77d595965d5bd56b55ab96af57c56e859f96c75add6ed5c396f75a656c15bbd7135b0969f5a056ea59696a15ac968a5a9d6795b416bf5ac96da5ca17445b556a9598d6a6585569059d16d65bb97425c5d7425bdd77c5b1969659f56b45af16585b6564b5a216f85a8d70259f568b5afd6f05c7972a592d6bf5c2d69c597967e58216d058e56c25d396a95b816c95a796fc5b1166f5ced6a459cd6995abd6915ae96d2588d6c059f96c55bc96b259c167b5bf56aa58bd6455afd6d05af16cb58ad6c25a7563a5a9d7065b7961f597168b5f416865b056435c8d70259f96745a3172c58416c35ab96655a116b85c616f55a0d7145a356d5593d6755a8168557e96815ab96c75b016e45c016ed5be565d5a516715bad6135c1d7645b3d697,
   0x66f196367119af66b9999683da0e65f1971674d96f664599066f99f366c59ba6835a2c65e9a0668c19e665c19a86815a0069a5a0b65e1a2b698d9ef64ed9d264f59816655a4d696d9c464e19fd681196266359ac652998267e59b865719b467019ab669d9fd646d96b684191e67199de68259b365a99ef66859ba641995164f99416461927669998b683598f665d9a1658d98166f19fa658994566d9a496651a1d670d94b677997c64d1a0365cda0566a992c66d997c6761963678d98e68899f166719bc64e9986647199b6829969686d97d66e598367c5983661596a66b99af663da0366b999e65c99366561993667195c64fd9ae65c59c266e59276355998675d9db675999a669d8ea647da2765959426639981659d9d565e594566459bd64999b86709934654593467c18f96709950651999066e599266559a9679597463e19c166459c166799c663e99ce660595167e594c65a998e64d598f66b590b661d9ec65919d4669199a65099cb651595665e595d64e59e065c997c66e99ad654d9b064ad92c644593764c592f6551994646997366d19d3683193466598e5658d999651d9cf67119a7661991d648d97c64f9938673998c6661981657d9b96515964665993f659d95d6751926658596a66dd926660598165cd95d640d95867d996465c193b64bd960641d96563559756539977678d8ed677997a649d93866199ea67398e664ad8f6657590d669191d649597b657d9626695980656191a6659969663591e646595e64dd9536651928647191d6689947655194465c992f648d963664d8f2650593b652d99365cd90e65298e86581952665191b64e598c651598e66cd9b463518f9642591462e991363b98fb6395958633d95b64f994965b18eb664992b668d90264d5902635d953642995463bd8e965e194265a193b65d99a0658193365a98c063e19a065818ed63f994863fd90c651197964718f2644993d64958c9667991765cd8f9639d9c165418f5666191a65f99036531904653d92f64f9996641597663e9911658d91d627d8df63f1962661d97566419b763d58f964d98f965098f7662d89864618d3645191d63ad93463118c86551966645194d63fd86a633186564219b2635d88664e58ec644191a64e5935652d8f0640197065c593a65198b263a58d864cd97163398db64118ab631593363a591c624993c662190a639d8e763018c362cd91f651d8c8635590a642d94065518ea635d92964d98c263c58f9624d8cd67218da63cd8a4646994d645d91663298e3647d92d66518d764cd8eb626d98e64c98fa65118f2638d94b65c193064b592b65a588663b991b63b18ae647194164dd8c260cd8d563118fc630d8d66231915639d8bf63b98b862698fb64098ef63e18ba63998856491910630189d65018c363318fe61ad8ca635d90361c58a5631592a653589a647d91a63fd8b7634990262718c9621187d61798e263f18de62d192563ad89063bd88d646989862c583c63e18ae63a187663918b863118ba631996d62c58d563f58816329885637d8ef6371923646589c62958fe6191950649991762f98f8637986f639d95c62f98e1629591f6411877638d900654d8f96475920632598c64998b764858dd62fd88362d185362558b561fd95e63b1894640987b618981463418a0618990263ed885642984863118f9649187b61d190862b18a5641593f63c587c625582665398d5627986263018a5618186b62dd8a365b98bb64c58f6624584860a189c61158fe62218905fd585060b18b463f58ba625d8b5615988262e57c663dd88863398a9625588b624589063c1833645990363b589c5fed89c614d924620d89061dd89c6229833627986f63d984860e5875617d84262e98ba61b187d61098126015920636984361c589161a588a642190b643983b62798ab6351801622d903621d8da62457ea63898a562d982362b986164c18bf62d587e62098b9636983261f983062018d96121889636d880604d80961e5835627982b610d87f60f980e63018e262cd83a61cd89e60d994360d98c463c57f661e585b61998b75fe988c62b985761ad84162b1824623177d61457f760c988062fd897613588c63c187b612d91961c18c6626587761b986860f185460a585b61cd86061ed8d063458a65f698125e9d8d6624584961a57fd639d8486085812614584460c582b60998ce613985a62d980461697f161d5941600d7f963618a061c98c860998385fe983b5ef9857621986f628987c614188860dd8ac630182464117c262fd80561758a6624190f626d8775f398d7603d86f628981961ed8c5612d88361898556015869622d875630183b620d83e62a587361d9890635d80a61b182460ad859615589461857f3612587e610189f61997f3615182c62497ef6019882611980e60d590a60a982c62c57a460e981f603d88a619983161ed8185f61835613979161797e1613182b5fa184d60498905ff5835618185c5f2d7d9605587d637584c,
   0x6b9dc1f6c51b496f45b3a6dc5b476e71bc56bc9b806d65bc46c99bdf6efdbbb6ec5b566da5b4e6e11b286badb5c6e99b456b89b636cadb54703dbd86bf5b786e55b636e0db1c6d89b366dddb7f6cb5b9c6b91b2c6dfdaba6dd9b356dc5b1b6da1b5d6dd5b156e05b756bc1abb6bd5b4e6eb1b6c6d55b506f6db8c6d59b726d4dbb66db5bbf6d71b446d81b736cc9b1e6c3db366d71bcd6de5bbb6b81b966c9daf46c35b346e75b526c31ad46bc1ad36d25b6a6b65b8e6d01b926d1db756b0db606ce5b6d6d1dbe86c75b6f6c79b6b6eedaac6b35b786df5ae66dddb3c6b4dabf6b81aaf6d6dae96e8dc156f35b106e89b9669b5b556a65b16699db486bd1af26db1b486c0db196d89b166badb0c6c21a756c41aca6cbdb3d6c31b006b19b366ccdb8d6be5b3e6c45af86d71b106c51ba56b19b556ea5b3b6c91ab96f6db1a6d75b816cadb186b25b276c45b5e6bf5b196bddb086b81b4d6b25ae76a89b756ae5b0b6c7da946d71ae66cfdabf6cc1ae66cf1b356b05b716e51b966cfdafd6c39b0a6b45b216c01b676cedaa86e69b1e6e01b646e25b616bf5b5f6d79ac36d2db546c75b316ae9a226b75b026b11adb6c05ade6c0db316badb646a35b0f6d95b566b65ace6d11b536b39a886b39afb6c81b306e25a726c29b196c59a7c6d41b136cc1b0c6d15b146b49b0c6e71b046d25b476c11ab06a75ac96acdb116bd1b136b99a9e6b05b166ce9af16bcdb6b6a55abd6999ad96afdb086b89add6b39b346a49a2b69c1b7f6c11b716ba9aae6cb1b5a68b1b646bc5ada6c39a256b41afa6b71b356d01aea6c11a956b25b856bf1b016da5b1d6bb9b0869e9aac6be1ab96ca5a766b11b246c7da956c81a786ba1b316a51ad16c85aac69ddb8b6b05abb6c89ab86bddb3669f9ac06b3da816a55a8d6b5da806b65ab66ba5b1e6939aa46c05a7f688dafc6ad1acf6b8daec6db5b306d0da7b68d1a6a6c11b286a31aee6c45aef6bc5ab76ad1b0f6bd5a966945a6e6b71ac06bc1b2a6c09a966ab5b306b05ae56bf1ae06ba5a646a55aa16af5ab069cdafc6b71a4b6b1db8969d5a816b95aa56a3daac6c71a646a3daa76c99afa6969a40693da9b6a3dab66a65aac6a3dab26b61b0e69d1b2869b1afb6bf9acd6a91aa86925ade69f9a526929ac96d41ab469b1aaf6945af36ac1aaf6ab5adc6929a076bfdaf16a45a336801a7f6a05aac6ad5a4b6af5ab26d05b2f6925a896a45ab56985ab46aa59e46b45b6e6a31a8c6a1daae6b95b106bfdaaf6afdaf768c9aeb6a6da376bc5ac86b85b066985b0e6729a696929b586b65ae86b11a7e6a0dac06cb1b5d6a01ad66945b51698da856a65a0d6b41a6467a9a6c6985a096bcda796aa9a4d6d59a796bfdaac6bb19fd6a89a3469f1a4b6a69a0c6a01ab06945a6c6979b1b6b05a946791abc6ac5a87698da286aada736d49ae56ac9a3f6a89a8b6a91a516b15a9c67d5a27689daa76965a2f68ada516925a116971a706c7da6069a1ae86bb1ab76a25a786861a4c6951a486aada576991a856aa1ab96925a5a6981a436a15a2c6941a6a6a89ad66925a4b6a35ad06971a526855a6b68f1b026729aca68d9ade68b1a416939a60695da536909a8c67a1a586a1da566951a7a6a15a5b6af5ae669e5a2168a5a75691da3e6901a0b699da886a55a326bfda486a89a546a1da116a1da0b6b55abe69ada3b677da4068f9a3069159f666f1aa36935ab96919a3669bda446a11a5c65e5a426a19a086895a1b6931ae46739a766945af26acdaa76a399fe671da7569d9a1a68dda716991a0a67c5a9a67d1a056c2da8e6815a4e6849a136705a1a6961a4f67f9a6769f9a1f6971a696911a2767019b36671a0f6971a226709a49678d9f967b999669119cb69719be6a31a736afda2669519f16815a1a6a69aac682da5168e1a086871a7d68859fe6745a4f68559c06b5da1b6939a1a66a9aa16895ad566cda496869a4268e99f366d5a5568859f76911a6268259fb686da0367d5a3969119da68fda6068219ad666da0666e9a3c676d9b3698da846991a3d68d9a066739a6067b59796819a0b6971a1c67fda54682da0968219ab67259af66cd99866f999d6a199f86859a1067999a86975a8b68799d667b99c76859a67674d9d56719a2b68ed9c068c1a006805a1565c59bd688197a65d5aa666cda0168c99b468f1a4c6a2d9aa6631a07683d9b667e1a296761a3a67f19c967a596a69599eb67a9a0366399c066d99e2678da256859a626a599ca67159b96819a2368f99dc6809a546941a3d68519ae6811a2a66b59e0677da0268cda3767f597666899fe68c99be68d59c16919995695193367859c86849a216831a076805a2e68f5a5f66499946a31a2c66fd9a966e99ab658d9ec68759e7679da2d66d998c67b5a6466f5a0666eda1068859d066159a667cd9d667059a268899d168519c566eda2566b199268259e6683196167a596265ed9a366bd99367bd990680598966d99e366259ec69f5a1f683d95a66e59ef,
   0x73e9ce77189ce97239d267559c94746dd637361d3674e9cf97389c8b7415cfd734dcba71b1c9e73d9d3d749dce77375d197169d2b73d1cf9763dd9972e5cb5728dd2f742dd6e7525cb375cdcaf7215d727529c6d749dcc97331cbc75a9c537301c7c72ddcec7405cf57321d327501d2172a1d047315d227351cc2757dce57271d2b74e9d2570bdc9175c5cd17559da27545cc77285d327425cfc7731c7e7505cd0745dcd475d9d0a70ddcc674f9cac729dc9072bdc5a7309cff7151cc07529cb97241d367409d337489c5c72e5ce6705dc517309cfc7321caf732dcad740dc637485ce47351c707291c1f72e5bf773c1cc773add877271cd772f5cc8713dd2d7319c8f7331c4d70f1d037471c9f714dcaf7355d0a723dd3d742dcdd73c5ccb73c9ca07569d0c7361d227201d03739dd087221cac719dd037729cc072f9c1e71b9ccf7361cbd7571d2c7421cfc7571c8e7171c826f99c4d71d5c7373dddae7109cb27369cb9728dcf971b1c9872e5c9e7309ccb71edc3f7109c1171a9c357215c6e72e9d237191c5670f1ce870c1c3973fdc6871bdc5f7281c5c7041c367401c6c71edcc37315d11707dc8174a1cb97265d017061c8e7189cb8707dcd17171c897339ce56f4dce87411cb57115c7a70f5c83729dc7973b5cc06fddc7e7295cce71b1cc87255c80736dc686fb1cfc729dca17435d097101d5d711dc787099ccc726dcb070a1c9970f1c487199c947175d53737dca370bdc6e6ecdc91712dc0671e5cb57411c91711dc9173b1c3d724dcf472ddcf97365c337089c4370d5c4e71a1d0370f5c937409cda6f51c8c72f9cba73adc2c74d1c8872e9c5c7015c4272c5cb47405cdc7071c477175d0e71a5bc171a5c1e70f1c8372f5c276d8dc1f70fdcb57269c0671b9c4770b5c9971d9bff7185d0d7185c4d72a1c6d7081c226ef5c2d734dcda70cdc856ff1c6d71f5c607375c227149c447131c6d71e1cb171e1baa72a5c2c704dc5b71c5bea6ef5c5c71b9c297131bd87375c9a72d9c707041cff7055c65702dbc96e89c8e6f51c716f09bc97245c607191d4f7195ca2702dc7f7049c4571b1cd0738dc407285cc97061c386e6dc797009bb5728dcce7229c4970c5c2f7295bfa7139cc27235bda7295c1072b5ca86f99c7b7279c42739dc786ecdc7571adcad7011be173a9be671b9cf37071c927119c4e7109c1f70ddc3070a1bfa720dc3a70c9c4a6f59c0e71c5c7771ddc1e7251c786f61cf673f1c1972f5bfb7169c8570f5c777155bf96f85c4f719dc767135bc16f8dbb870e5c23710dc496f65c386fb1c7071d1bff7091c4b7135bb97171c7471b9c1f7061c7c7275bed7229cb67051c456f15c536fddc657109c8d715dc5c70d1c10705dc626f8dc6a7225cc9701dc3b7185c7a6f2dc577151bbb7051c057079c136fcdc017061c02711dbff7079c4f70b9c1f70d5c557095bd16f69ca87149c5b7039c3c700db756de5c387171c316e91c1b7199c677295c8171b5bdf6fc1c3d71b5c5c70a9c5370f5b766fa9bea7089bd06f31c6871c5bd070cdb946f89ba171a1c1e71c5b667189caf735dcc370d1c7b70c9bf17071bf37169bc16e09bd36f79c3d7059be5715dc247089be37101c1e7125c02704dc6e6e75c856e05bb87289bbd7009b0f6fd9bbb6f09c01719dbcf6cadbeb6f79bcc7159b4c6d5db9e6e01baa6f95c6e6f9db4b6fa1be26ed1c206f21c166f19c0370c5c0b6f3dc056fd1bfd6e69c026f65c227035bb76dfdc0f6f55bbf6eadbb47251c236ebdc306f09be16f49bcd6f75bd96ed1b9f6f35c486d8dc226dadb4b6e85b7f6ea5bac6fcdbbc6ec9bb06ef1b9c7071be86de1bb36dfdc086ec9ba17065bb5704db557039bf66d69c6b6ed9c736fe1bf36ecdbfc6e6dbcf7241bc76e75bfc6ef5bd26ea5bc66d75b7d7145bfc6bd1c156e29bb46f01bf47035b6f6eddc0b6b7dba46e51b866ee5ba8705dbab7235be36d41b017041c1e70c5c0670a5bad70c9bc26fa9b876ed1b8c6df9be57189bec6e59b686f5dbcd7275bb76d19bbf6f6dc576d65b987095bb47085b997099b636e45c3370ddc136f65bf96f45b576e75bbf6f09c246ef1be06df1be46f3db596ef9ba86e01bbe6fc1bc56dc9bb46d01bc870adb556c91bf16c75bdc6e89c6d6fcdc026de5b036ea5b686f35a806e05ba26cb9b856ae9ba7716db6a70e1c336fa5b496e19b8e6c3dbd36f7db746ce1b966d8dc1a6d61be36d95b996fddb2d6fb5aad6fddabf6e01b7a6e7db7c6e95be96e0dba46df9b7f6d01b556d79b8a6e95bbf6eb9b466c51be46c79b956f25b4e6fcdb366e21b5f705db376e95b8a6dd5b8f6e25b366d19b626d01bce6ebdb0d6ce1b606fe1b4d6e1dbb26df5b946f09b776eadbad6e9db736bc9be46eadb6d6e39b986f99c1a6d11b536cc5b726ec5bcb6d51afe6f75b216ea9bd86e01af36c81b7a6d7db8a6fddc036f39ba06e19b486de1b9b6cf9bc06b91bab6d89b246c49b5e6b21b3a6c4daec6ca1b326cedb5c705db40,
   0x78e9e9d7c31ec67b2de217ca5f477b7de2d7841e5179fde847b75e6e7af5f017a79e4c7a49e9e79e5ec27b89e337925eac7865f597a31e7b7a79e9a7ab9e787b45e5e7c9de687a55eb87b45e93784dec77b01e6a7b65e827b3ded67941eea79d9e5c7b39e877855f4778d9ed97ac1ebe79a9e517a05e857895ee179e1eb67a91eeb7b75e4b7bc9ed17aa5eec79e5e927b51e2c7be1e607a99eaf7839e977b2deea78d9e4f78f9ebf7b95edb7905e1f7905e55791de9f79d9e4f7af1de07995f1876ddebe7a71edf78c1e697929eb07955ea277f5e6679dde897ad5e737af5ecc7aa9e5d7959f22763de057b35e4c7a11e567a79db1792dea37a55e257a21dd1786de4d7945eb07ad9e927a81e7d7a4de087859e4c79e9e4a7945ee97921e5b7729e52788de897839e3876f9e537a4de347979e4b78e5e117901e707805e227a6de497bc9ec77afde5f7841e0478e1ebd79e9e817a21e977bb9e5379b9e59773de8f7d0de2b78b9e327a15ec579a5e88777de987ac9e5f77d5f3377d5e6779b9df17a49e4378f5e3b7951dea781def678c1e3e79a9eac7631e497a75eb27779e037b31de57b2de0a78cde0c7a29e3b7a2dded7a01eca79a5e9976fde457899dcd7a51e5b79cddfd7861eb87899d6b774dddf7b8dec97981e2477ade4a7a99e2b7951e8477add9877e9dfe7bdde84784dddf7869e4878b1e627869e5e77bde367909dbe76ede7b7935e357695e3b799de4f79fde8c78bdeb279f1e4b7851dee7865e887885daa7945e1f79dde1579fde1d7855ddc7859e9479d9e5e79adda77801da87829e657871dd37a0de9277f9e217659e3679d5e2577dddf97a59e037901dad77e1e5a7799dc676d9e4b7879e2a7871e817825e8b7935e6478c5dea78c5e08782de5f7925e2b796ddda7805dad7801e4f7a9de537855e8875e1e4077d5e5d7a71e1e7919e407725dde7801de5791de5478d1e5f76ade8d76c9e1c7619d91760de2b7a39de278f1e16792de4e79c1de278a9e857601e5b780dddc78bde527761d817735d607715db07711e317671de377c5e9e7931e3b78fde0878b9dd77749de276e9df47639e4778addd57771d8a770dd8d77a1d7e77f1d4a76b5d9d7761e737929def7879e1977b9d887729db277c1e2f76e1e1a77f5dfd78b9dbd788de427689de877e9d8f7515db978c5dc577e5d92760ddd9778de3a748ddde7861e1176a5df5797dde67845e497561e357a11d437909dd77615de37735db875f5e2776dde2074e9d9e77b1d8e7789d6076e9dcf765ddbd75b1d497a5dde67795dfd7805df676cde327735e367a59dca77f5d817a7ddaf7861de0776ddc47829ded76e1db3775de047705d8b7735e6b7775dfe7921d977789dfa7755d7876b1dc87771dfb7701d987549d8577ade0d78d9de3763ddd67839df976d9d887805e357355dd37731e0e7465d8476cdd9c786dd75767dd2377fddcd762dd6176c9dca77f5d9a7841d9d738dd9f76c1d97740de4f75a1d1e7519e3b7579de37629daf781dcf8788ddaf75c5d5775f5de075a9e0d7861db576d9d9e76e5dd3755ddb674b5e027551d607951e3f7799e0f74d9d6f773de0e7655da07871d5176e5dad758dde473c9d3b7895d5b74c5dbc7665d907809d8076a1d8174f9d497749d6873f1d507369d5477f1de87611d6f7651d2075b5dbb7791d397581dca751dd6c73d1df37701d8874b5da17631d7277e5de17605d6d7679d2e73cdd897509d887585d3b776dde977b5d7674f9d4876c1cf37505e0c769dd0e75d1d0c7751db97469dfa7581dd576bdda975ddd917659dcf7579d9175c1d6e7489dc374c1d1e756dce97349d78760dd7577c5d527725d6678ddd6f778dd3874fdda07355dbe7655d7975d5c9a75a9c4e73b5d5d7531d457589d2e75b1d8874dddcd759dd8f7635d317655dc7744dd5a7431d3b7435daa7621d40748dda07615dc675f9de1762dd4e75cddda7511cfb7635d3578a5dad7701d577845da37591d8672f9dc2762dd2374f5d6775cdd4e7439dad75c5d9474d1dee75a1cea7705d5c7859d227799db675b1d487629dbb7441cff772dd3c74c9cbd75d9ccc750dd9374d9d3f73d5cac74b9d5873eddc475a1dbc7605cd77461d9573add0674f5cfd75fde0b743dcef7531d6b75cdddb7599d3c75bdcd77405d30767de28740dde07585d1673b1d9775cdd5d7285d5277c1d5c7451d7775b9d607585d8a740dd0b74f9d597439c59716dd6c74edd3573d1ca3745dcdc75b1cd27389d6d75c5d82755dca473edc937489cdc7439d837281d6d7495d91746dd477301db574a5cca75c5da675b1d6174a5ca07479d4c73fdd8b7685d2972e1cf57569cff73e5d0d74a1d88772dd1974e9cba742dd357481dab72c5d4b7639d607665cf7755dd037329d3a7585d7b75edd5d741dd4c7531d2d72b1d1b766dd49768dca174edce075c1d3b7475cb17599db17519d4574e5ce7729dd1c7371d1b72b9d4a73ddcc2755dd26737dce8727dd947235d2975b5ce5,
   0x83320517fa9ff780b60a480760757f72085817a00b7fd6055809603a80d20647f8dfed81ca0b980fe0d3811a03b83da098818e05082c60447f9e0f5812e0b5823a02680b206382e20c9818a0607fe200e803e01081b5fde8179fd08166071812201c814603f8101fc28111fd77fc5fea81d2066811204d7f19fd380ee0937f8206b812a00f7fb5fb6801202b7fe1fa97fb20747fd5fbb829dfcc82a9ff17f8200c82260847ea5f5c7fce073825203c7ff9ff18069fb780960337df1f3080b9fc57ee1fc4813e05e7ff20078141f8b7ff20cc80a1f73820601c7f41f8281b201b81ae07a7f21fea818e00380ca02a820a0417fc2003805203e7e9dfce818e06d7e1604e8159f797fd9fbe8169fd8820202c7ef1fa78001f807e25fb082a5fe78051f397f81f677f1600e7e95fbe80ee0197cfdfc482520b27ed9fe77ed1fda81b9fcc7f760697d39fc880c1fe8807e028823a00c812a0177f99fdd7f09fde7e1dfd4810a0047f760187eca00f7fd204a7ef1fd17f49f9a818602681b601380660017b65ff780b60247c95fb37f420077f61ff78151fd77bf203b7f1df637f35fd17f45ff980adf987f8e08c803e0167f7a0307d21fe98091f9d7f9a0678075f227e4e00b7e65faa806603f8081f827f0df8b7fe5fed7fbe042804203b7da9f5a8041ff17f0e01a80ba0337bf205e7f31f49802df5c7dadff380adfe17fcdf988045f507f11f6b7f9df7e7ef9f707fa5ffa7db1f9582ddf917f55ff27f6df707fae0117f5dfd07d0207c7fd5f8a80860087dbdf797fddf6f808dfba7eb1fd67fb1f347f21fd37d160017e8e0198019f6b8255f458059f607ef9f837ce9fb87cc5fad7c01f2e7ff1f7782c5f817d99fe37da9f7e7e89ff27f15fd37ee5f7d7ecdf467eb1f847d7a0327e65fa37eb1f7f7dc1f7e7fce0517e360677e4dfad7c5dfa97f7600e7ebdf2e7f45f977d35f877f0dfbc7e4df577e19f867ee200c7d2dff47fba01e7ea1fc57e05fc77ff1ff77eadff67d4dfa57f85fac7df1f957eb9f5b7e01f627e91ff97dd60058031f257f85fca7d5dfb98109f637b69f917e45f9c7eedf777d4df377ce1f667fa5f627bedfa07c65fa27e19f917e8df94816df9b7df9fd57d8df217cb9f957dedf537e51fdc808dfa37fadfb480620008019fdd7e85ecd8129f797b460027ca5edb7dadfc57f31fe87e7a0037f2a0347f3dfa07eb9f567e51ee27cbdfd77df9f987d85fe97c29f987cfdf8f7e09fa37f69eb47e35fac7cddec57d61f027db9f387bfdf517de1f987e0a0377b41fa67d4df8a7e09f4d7f19f6e7eb9f367d020377f260037d35efd7d5df857d660107ce5f687d7df617ca1f2f7c85f3e7f1dff17e1dec47eb1e4c7ca1fc57e0deec7c59f1e7f4df797c95f487c89f857f21fbe7d75f297d45fb77bf1fb27f25ee27c9df047aa1f677b31f837ee5f137c51fc17be5f0b7c61f5b7d75f5c7e45f647e65f387de5f7a7d21ef27cf9fd67e55f7d7b31f3e7cd9f417e15f957ba1f5e7da5f477d21ee5800deae7dcdf807b35f597cc9f8e7db9e457dbdf4c7e85f6a7cb1f6c7d75fba7d59ec27bb9f297c85f147e51f6e7d1df577eb1f337d71f0e7ea1f3b7dadf037cf5f4e7cd1f507cb5f967af1f017bc5f457d6df0f7d4df737c81f0e7ce1ebb7abdf287df5f197cd5eb57d19f787cf5ee77cedf177c99e927a8deed7d1dfb97ca5f4a7ba5f077a7df967ed1ed47c19f897cb5f777c31f037e25f247cf5eec7bd9ec37d6df047cf5ec17b3df217d39f637eb5f007ed1f1f7cbdf8c7ba5f4d7bedf177d6deda7b79ec97eb5f6d7bfdf2b7b9df237d0de5f7b75ecd7f05e697d09f257d81ebb7d3dfc178f9f557d49ed67ba9f317e49f207cadeb87d89fb07e49ecf7b55f827a39ecb7a01ef87cf1f807b45f027bd9ef17a91fa67c85f367c41edd7a89ed37bc5f1d7a91eb17f39ec47b35fbc7d05edf7b79f197a69f4d7b55e8779d9f9d77a5f017bfdedd7b3df277b31f127bc9f4d7c15ee37d31ef07b19eab7aade9a7af1f277ab1f577df9ec078d1f707d3def67acde7e7a8de977c91f3d7a65edc7dd9ea47b9dec47dc1fa37c45e817d0ded27b85f487a01e877ac9e997c65f1079cde707e09ee47899ef27e29e887a8defa7bd9ecf7b8de8f7ca1f037c59ec97c41f137aedf137cf9e6a7b15e637b41e397aa1ee77a69ec27a55e8c7ac5eb27ae5ed27c19ec27be5e917845e8a79adf137a81f037bd9eb97d81ee37aadf1b7995e9d7b71e6379cdeb37a5de697b81ecd7b79f567c1dea47be1eb379f1e9a79f1e4279f5f0f7cc9e9b7ddde8d7c8de6d7909efe7931f137b69ede7b6dec07b31e677939e687aa1f027acdf017bb5ebc7cd5ec67c25f517d05e857ce1f1b7b9de667b6df227d7ded07ad1f1b7845e507aede767ad1f207951f1b7ae9ecf7841e927d15eea7cf1e757c1dea57b9dede7b81e5e79bde127ab1e9e7c29e6e7b9de6e79d5e467d85ee07b2de0d7a89eaf7a35efc79b9e337851e3d7a55f6f7a45df279d1eca,
   0x893e19087ca1f08662230861a14787ba22586ae168885e27a87ba21a870e1b6882223286f22ae88c21df889223085a21c388aa20387e621a87e21aa87de1fb888a19986aa1bd878a17987c621486ba28e86ce1aa877216a887e20b859a2138632127879e27d874615384f621e868222287520e28996254875e13e852e1a7880e16786aa19286ca191852a20f870a169886e1e986be1ad8722286885223988a61c983f616a86be15189da13b864e1f684ba1f584761ed89d2197873213f868a1458b7e200891a17287121c28776184897a21989421ae85ee191887a17d8746188846616b89361a487460fc850622886be1b585fa23385fe1c3864a1aa857a17886fe1d4879e1c4866a12c867e1fe87961c3879212783ba16c86ae19e87a614186421f6855620e875a1c386b61cc86ba181882609e85be1bf86aa10c830e19a869620788b216c84121b3857617f860e11c870a17a881a1608a4a13987a216e86561c084be19986ba18987b616f869a1e58592176849619687f618c830a14b86861ff85a6186894a13e83f224b868a1ff88121f685561fd8526159853a1a78372184854615884f617f872e10086a21c7854a14a84a220986d22a987ce18b878e1e984fe18c840e1cc860212186161a98562242872217083c217d8486194851e1cf86b610a85ca0fd866612e861a268855a138874616d869e1c7881a124877612f8622185875a1db867e185867e1c3872215d86a21a385e617583da15985fe21b87c216e855e1bf878a1ef859a181831a0f785b20e3855a12084aa1c2826212d866214783f615483da0b084720fa8432182876e1aa857218d848e14f85b610686f2118848a14a87d21a4852215186e6222846e0ff83c21a783a213b847615586560e5836a0ab857617a854a17486ee171849e19b85d218585ea15d83020f584ae17285c219f865217c842615384ee14584d60e6865615d838611a842e18a82da115872e17886ca100881615787ba13b85fe14684b20ff835e16f84820f18652158881612283f214f84aa163842619884f212b87361bf868e15584f6197839a100839619d84a60c3813215484ea159821e0a1869e19f86ca125860e12286da0f385a2152884a115869a0e8842214e859a15c84f214e83d61708592122844611d852e0fe84420ec859e187868a11b87a20e0863e23a83ea1c784e61b0823215b82d616b868a0ef82be153840e15782ca15286c6140839a14583e613185f2128834e11184be11f84fe15883a61498276172850a123864213e838a0d682061558412120833e0c381a21158476154862e16482f20ee842e0d6852611c850a155838219285de16d84a610783de124820216a847214485a6103866a068826a16f848a12a843a11f855e17c832e07f843a0f1837209783c218783420f483ee0f682a613e83aa15e82b209f85160cb832e0bd846e115879a13f84660ef7fea03e823212a84b20b582ca0d5840a0e3828e166847211b83ba15e83d21f183a611285160e583b2157820214684aa0c0837210082f2159857a100849e19a83ae14682260ba82b2138803607783de0ea84fe0c883960da85e60d482c60cc850212b8366138839e0c9817202b850604f847615984620ee84120d883c6081847a0f8834a06c85fe0b1827615d85120e284d20d0848e09384be12b83b6071829a0e3844e05a84b613384220f583a20bc825e0b5826e0b8850e0f184ce07e82420fb80660eb823207b83320c98041ffb820a090812e14e84420dd843a0bc82c20ce7f960e583ea152847207c83c20dc841e05383ca0ca8169fb5837204481b2100801a0a8801a0d082ce09c82ea05481e9ff5857e0a4825611e80c60bd831e0b184aa1248386056849a05184120a482c20a2809a10c844a0a982be04184f60d7839206a842e101832a06e825a0f680de0f1834608b836a0a281720f082e20ac80d60a683f209c827e11f817204581b20b280fe01f82b609183b60c983260ba82620e383020d784aa0a58322053807a0c4814a099844e0b480420b4825e1508465fd483560f082fe05581c60ef816e05a811201083360857faa0bc844a05f816609e81fa09a83d200f82c20b782f60b084b603c83d1fda84f614f80b605e817206e8312078822e05a803e071815a0057fee07b82b20fe82020d082e60ba8279ff9851607c824e0ad8312027812a09882a1fe981a60dd826a0a77f4e00e7f4201d814e01e7ffe0a97f8a077810a06681d605b83fa0957efe07c813a00d7ff20d78296093834a04b82760ae840e012831e048812e0be856a126821a06c7f920bd819a050826a0e582de0a2836a07680d60d881ce06c822207d815a0bd81f20a180b20368205fd5836207f820603181de12d7f060537fe2019815a0897f3e101810a03782d603a8075fc07eb20c580da0bc80a204e8239ffd800a047811a010835209c81be064812602883b203480ce07d825a05a80520b8834603581260c180fe00680ca03f7ed5ffd80fa00e,
   0x8fc63e78dea40190b62f98dea40e8b1a3bb8e2e351905a3f48d2234a8c3a3639006361901e3648c423768e123978bb62d58e8a38b8ae232f8d523b08f163498e123858ece3998c1e38d8db23e38dbe35d8b922ff8f8a4068f263768cc62c08e3e29f8d4a3bb8bd63988e424288d7a3878e263278df23a78e163068f863998c923988dea46a8d4e3198c5e27c8d963f28c7e36a8e523168c4e3538d2a3358cb63578d063cb8d623d08d7a36f8faa422909a3938d022f88dc62f78bba3038fd23dc8f663458e1a3378b4e31f8c4237c8dc638d8d1236a8aea4788dee4118bba4078cba3ad8c663c08d1a4358c823868eea3af8b723d18c863448f2632b8ea233f8cb235f8eca3df8cb22fc8da24158e6e3ac8d7e3268cbe4358c8e39f8d7e36e8dba3798e0e2bd8afa3c68c6a3488c323708c8e35f8afe3468ca23508c6a28c8e662698ca635f8cc22a18c822f08c762f68d063ed8f323948b923b28c323748e8a3568d1a35d8ca230b8b5a3108bbe3518cf63578bf63798c623118c8a3288ada27d8be22d28c4a30d8e322fb8c5a2f98eaa34f8c4e2e88d3a3208bba3b58d822f78e2e2a98e2a3288c3e2738cde26f8a9233d8fda35a8b163408c0230b8c663238d662fd8e622bc8bc22a58ece38b8d0e2968d2226b8b1e2d5893a3d98d4e35d8d8e3808c2a3528d1a2508f323168cf22fd8e263238a6a3938cd63128b1a2cd8cee2e88bda3078a3a2758c223058dca3378d263118e7e27a8ed22e18ce63428c6a2e28d6a3e98d263148f9e3558c222a98ba22fe8c0e2fd8c9636289da2c68bc22d68b124228a522858d322a68f6e2488c8a31a8ca22ed8c9a2c38baa2f78b1633b8aba3688d1e31f8e263278d562f18a8e2dc8b862e68cd62e98b7e2e28c4e3708d7a2d08e3e2c78b6a3428d0a2b68b9a39e8bfe2a58ac22d2884230989ea2ec8bb62c28caa2c88c2a2a389c22d388d23308dfa2ee8b1e31a8c762498a563258c322b78a7235788e62e58a363498b662db8d322e98ba23088cca2df8af628b8ac62d88c962b38b622e98b2e3448c563278af230a8cde2778b723028cc62a68ad62c38ce62038bf236d8b1a36c8c0a3ca8a3a2be8c222b28a9e2838bde2f78e063048c222f78aa62fa8bde3278b7a2c48a822c08b9e36789463588a6631488d22b98dea2ab8a322c0888e2758c463798bc63148c1e2998bca2f48e862fb8bea2998a522b78d2a2d68a7a2a98a8239c8b1e2488d1a2788a122ed8c2e2bb8c1a3118bbe32b8d0623a8c5228d89562988b8227f8ba22978b6e3748ab621089222ff89aa2dd8b762938d0627b8c7229d8ab62e78ace2c389c22cd8cb63478c462b789c23288aa629189f2353895e2928b3e2d88a322938b3a1f98d462608bd226f8aea2338c162bc8b4a2f88bc624b8ac22a089722728bce3168c062d08a5a2cb8cee2e88a7225c88722e48ab62348a3e2718d3e2198aca38089062098a3e29389a22a687fe2e38b662bc8cb22a28c362878a2e324883a32d88823098a4a28d8ac628489622d78b6a26f8cba2af87d229c891e28a87ba2ec89e623a886a2218a0621b88d231f8ab22d788ae22e8b4a30b8b56234898e31d8b962ad89d622f88e62478a7a2b08a5a2a58c1a28c89be2a688aa2c8889621e894a1b4884228b8afe320888e2b688f62178ad628c87b622c8cea2878e222898b5e2be892e2d6881e2e5892a22487ca25e88721ac876a2238a8a1c78ae6227878e2368862277890e31387c61f48aea1c2898a24189a61cd8abe2be8a8e214886a28e8aca24e89da1fe88da1d6877a234881a2da8b0631c87a22b388f21408a5e2328a92277893e1e8875225288662698a162c6883a25d89b22a0892a29088de2d988b6241888628d8b6e20c89b220d8b1626389b220b87be2148b1e27688421ef885a2708c0e251887222b872a2b88aae2d288ce2088a3a24989be28f88aa2458bea2588a562648a86275876a263883a2828a022608b86296894e23c88c628f89321b7893a1b187c62a58b1e1fd887a265877e27486ae2458aae1e6886a22588b2282880e2538832268882223b89622b0896e1c789a625287ba247894e2638786204898e1e3893a2b88662152890a22988da24d86da24388d2273876e2628ac618885a21f188722088b1a259896e2f588a220b876629a87ce2d888f21a0893620e878e2d38c8a2af88ae2318bb625e88c21c0883e201881a1c1886623f894a28687ce2788796314879e204873a2368ac61e9889623d87fa20489d61b8899620f87e619289c61ae88422638a1a22f86c61e188321e5885a242899e1ec899226d86361de87ee28f87362a58b5620e84be26b888a2188a0e2ae87e226f8a6225c870221f895e2c7886a1c788b61e488de23086fa1ee85f22938a6a1f387aa1d4865a1e0899620d887223a864621d863621386ca22e884a1c288ee11587c21c2858222587ca25c87062368be21b488e221187f220e88721f387a617e852e21f8ab21f088422778b2a213867e1b2,
   0x95ea55d9522589948e55995925af920a50e930a52a95064f8947e5ba95c24fc94f64c7966655092aa59093be57c953e531938a53d93fa51193be5b9966650594ba58e92be5099432552964e4fd939e507952a57496de546945256d93ee56993b6555943a52b946653c973e54d95ca4e194923ff95ba4e693ce53694b64fa95da4f69312575935a4d7931e4fa952255e914e4c094564f692b656f92fa54991e250f959e4e9941652a95665d893f24f291b6439958255e93b251993b64a495b24f595564f9955a542948252192e252e92c249d9672508915251192b64f894a656b95b64a196465a293ea52a935a54c933252691fe4f893a64d092f648d91e2478946250293864e892fe57793fe53b93464c093c654e94e649a94124be95a24ac92da4d1965e517926a4a29292494949250794d651392c251993a652493da583942253492c24fa9496543940251294e651095ca45494224e0939e46b948251492ea4c791ee451930650294fa51691e64a6944e4de944251f92f64b3935e56a958e49993f657995e24ff925e4a294d642b91ba4e694424c096de54595e64d193f656195a653f9446483964e543931648d9242539918e56891b64959242545936652a946248f912a501922e4c5938a4c5934e55c950a4fe92f246793d245f95aa4bb95ae4de937e4b392464ed93ee455942e4e993764c1942a4df91be4b593064a9953247994c256a946251793324d0949a4c694064cc92ce3cb918a47a92b244b93564b393aa52294a251d929651292125a192824b7934e4e7911643f91264a9917e507909a41893fe43690de48790764fe92ee53f902248390f247193864cf92da44e912649a951650d91be4d4914e49a927a44390a64b39256471945a4bf942255894f24a0917e4dd93e655b95a64aa94824e294364b1924e4d8930e4d88f5e4ab941e3db91c256b91e648491ae4d19362477928e4c894fa4d1936a48c91ba3b790aa453940245f911a46f91d641f936248d927e498937a4eb912651793c6506921a43990c642b906a4a2951a55691e64c6912a4be95524ec919e4cd932e47793724fd93d2492942645591ae4a38ffa4b491424be90024af91c2470922249591fe42b91e24f792224b3934e4ad9112460924a47b90464bc91c647591ca45192aa4f790d63da91164d292c240c92924b4927647490ae388931248d8f8a437949246a93824d090b63c492b6457922a40c93664b8923a46192fe4628efa43492c64e393a649193c246190de4cd90463bc92023fb910a41b8f423fe9266493905a44c8d7e44d93863e194324518fea436918245392b63c292a23ec8e9240392be45990ba40590ee4a991e243b8d1e4cd931a3d1913252a90de3d39416429901e48490723d7918e45291fa4b690be4cc916643990da435910240f91e645c91124808f663e1928e4a58eae43c90063d98dee3bf90ae4308fbe41193b244b917a4c88f0e3e18f5a46c90e641893923e38f9a43091c23f492523fd905641692f23e3938635a91ae40e923242291024478fba3bb936a4e38e8a41e923a43690b646d92ae4ae915239c8f8a3db91f64748e6a45092ce41f901e43d9192459906a43c92a65139066414913e44390464d78fe2400900a440919a44e928e3b491623f68e2244991ca3fa900a3fa90f246490424ae8eb645591ee44b8dd64618fce4058eb248291263ec90f244893ca46c8eda37f8faa44f918249f8cc24168ed24a78f0a3f9904e4278ec6478918639190be4338db24b38fea3ca910244d8ec23ab8ce64a291d640a932e3c590da448900a36690763d490a242c9052432920e4368e1a3ff90e2447901e4548fda38d8f7a4078dda40091a63d78e2e3e790a63f690263548eea3ce916e4888f623f28ea640c8d6a4458e1e4278f1a3f78faa4668efe3bf929e437910a3a2902e4118dee3db8ca638390e238b90d23c18fc24178ec23cf90ae3b4905a49690f63a78ede46b8c5643f8fc23c091ca440909e3838fc6441901a3c58dc63de8fc63aa8eb24518e2e3bf8fc23988fee46e8bc23df8eea3428ede3548e323dd90fe3ec90b23c8903247191224a38ea636e8fde3ff923e44a8f1e3d390e63e1914e3cb8e1e43d8d763a28fba3cf8f5a3928f323d88d164368e42379907e3ea90d241c8d4e3fa8c4636c90ae3b48f5e365907e36c8fee3848eb63ce90524148d523218ede2b98f36339911a3ff8fc63d28e5645e8e963ad8dbe3638f024608e5648d8d723cc8e1a41290b63fb8dea3f28caa4308ebe3e38f5645e90764368e1e4818d523f18eee33d8de23bf8fca3308f063938dee35e901643b91f63488e9a4068dee35c8d223cb8e1a3658e923d78f323a38e7e389900633b8f6a33c8ea64158e963a68f323a48eda3d7917e2f88cfa2f58e5e34190b22fd8dc22ff8f6a43b8e1e3328e96380912a3be8f9e332907a35891263f58f424068efa3328b9a3b68daa43a8f363f78e822ee8faa37d8eae4128f563a98e2235e8f7a3f88fda32a,
   0x9b6a7639b9e6b79bc66d39afe6b69bbe67b9efe75b9c1e6e1991a7029abe6e99c9a6319a0270e9a3a72e9b4a6b398d66b699f671d9b6279a9cfe75c9ad26c69b066e39c9e7889afe6b89a3e78a9bb2619988a6509c6266b99c26699b3a6d79d4a6c09b5a6259b966d99b0e6cd9cb264e9d126959c466ed9bc26ad9ba67039bba67b9ba27399d226519ce66699ac66819aa67139c6a6cb998e71c991e6e39c1268398fe75d9a066fd99fa6799d3679098de6989c8667999566d19bce6649d9e6ce9ae67959bf2736987a7149aca6ce980e7269dc266e9cde71a9a9262f99d26c1974e69e9bba6d39c6a64c9d1663e9d126659cda6d898726c09bea6d49aea6c09b3a71b9c326179ba67239e6a7059baa6349a4e6a4987666f9b9e6019a966949bfa74c9dce617998e69299066e59c0e6f09b1e64f9a565f699666089c526789bea5f4988e68298da6cc9a1a6b59c1e5f39a8e5959a4664d994a69d982a606986e68f9a426bb9b12697994a7229b4e64a99ca67e99926cc9a6e6329a666c79b966a89a2260b996e73798566e799fe6949a966819baa6cb99be63a96de6b39c4e6d99a666af9c226349ab672c99ee7179b666a795ea6929a7e663960665a9c3a6a79bda6ea9b326ac9ba66499bd26ed9a2a6a69dc66729bce69099526029ad668898ce60898ba5ee98ae60497ea6ae998a6ac99ae62d98726d898ca69a996a6e7985275997f66b0974664b99126209ebe60e9b3e6aa99a661d9e425959a2a6229baa6c59c866389a7e6739a5a6e7989e67c98a66939a1a6379862682982e69698da64f989e66499265db97e265b98b66c598aa62c9a0672c9b926899b1e62e9ab265b96e260b97be60d9bfa61e9a3e5d99a2a6a59a6266d9af26c597026a69a826119a465ec977a6439b2668799e26c1973e6639a3264f996a5549ac66d698426a1989a61d9a5a6189a8a67a987e675980261c99a26489c4667b9bae6759a7e627970a73a99ea646984a6359aea691988a61f96d668a997e65a99de6d798925d597e269598ae5d8977a6489cce6ba95aa597965267b9872638982e6b3984e5e299c2680984a5a4981266d98fe66397d26e2987a6179b5663196726b89a526c9999a6a5985e5c599825c9983e686989a62798325dc98665ee95fa5b899ba66f9abe6079bae600998663398f269a99ea5fb99765ed9a7a62197aa68799be5d797565ec9a0e5bd97026bc989a61795f65cb9626699988a5e4982666b97ca6f497d25b3983a598993e64a98ea63298d65dc98ae669993a61d989e62f97965b199765cf982265297aa69698d65d4986661e993254f992a5e6976a62398ba58095b25f798d6620985267f9a6a5a296ea56b994e5d79aee59a98666bb95aa59e99f2611969a6449756648931e5d3962a700968e585970a629983e62e97266149a7e5ca986267e996e65799b263d967e569977660599064fb968a6ab94d263597f25fd973e63f988e5ca97f25c3984661499c25c396c264f980268b97ba64096da5ca985a57298465ec954a55a991e694970a58696b260d99825dd97fe5f096de676990a575995e586972a55699726c197365ed973e61b969e62c97165c6974665096fa60497a262295265ae99f260a993a546992e5b3946a57598465299a2664994da64a96665d5947a60f9636601967268998fa5f099be59f96ee5da9a965fe97c65ad95f663696e260b991e5b7964266e985a5c197265a99736579963a5f7967659896da5df97f668e98525f495fa51b96465b294f2519980a5bc93e25ec9a22572941257598a258a955a64298c25f895665b1997e552970259b958260c97e661f9712635968e592963657e984a57394da61497ae5ec98f25b0971652e980e57c971a5f1958a565985a545967e59e96965fe969654196c657797c255c95ea50f965e5ed93865a3971650193d25f8958a5fd95a656896a650b957a5da94f25f5987e4f796ce5a0965a593957a55e962a580974e59195ca53d964e60194725b9950656999264f298b659f946e51d960653e93fe5af9b864da972652b98a655d947a53a95525f195de5ae95ae56e96965469602515968251596ea43b934a54898fa5dd95c263b9612592966e52c95b64d897525b4934a574969e590950e4fb948a5eb944a5ae962a55896c652b97265679712584954e5a1974653c95b250f95464de94ba4f095565be95925f595ae5a4923e51b958655b97ca541948e52996525db94ee4e1952e58b950253193065b894f64fa97ca600986a4f9966653595d251f95c24e795fe58096a663b9462644951655e93ea50594ba58f970e53b96f64d897ca53d90ee55c96d652591724e99332511963e52995c25af943a5ac94be5019502548956e5b1939a621948a4ed941e56593da4fc92ea5589512531946258593a251393ee5d094fa59a949652c95ea581954a58595aa551946659196325a895da4e994f652a94ca4d696fe500967a4c89542545960252895a256593a255494ba4b695f2597,
   0x2710a08675ba0b688da0de7c2a132864a0227fe9f6686b9f5e80c9dea8489e0e84ca0b275fa0f27d3a04279b9f96783a0ea87e9dee7e0a1727a0a1c27ad9f927e9a10e809a142862a12a7fe9eea78b9e4e801a0ca7319d568369e4a8089f3a7c29da27eaa146815a0967aba0aa7e9a10e7d9a08a848a0667ef9e8e7869f0e80e9df688a9faa7a99f1a81ba08a7efa15e7259f76809a0328779f567cea0467e69f4e8189ff67e6a18a7c1a24e7d59ec27989f9e816a10e7659fa6871a0e67aca0027d79f567f19f5e7e2a04682d9fb27dca0d68479fd28119ea67b99dca805a27e832a24a78d9fd28339c667fb9d8a7d29ca68629f1a7e19f7680b9d7a85da1de7fd9e8a7479f0e8c49e0a7879e627d9a2767d79e4a7739dc6807a2a27bb9d26785a0be794a0c2812a30e7939f5e7a8a0d27bba0e6848a196827a1427a89fee8469f0a7aca11e829a11a7b39ea27e2a19687aa0067daa11a884a16a7cc9d3a84b9df66df9cce7b19fda7d59ed67e39d9e7a89db68109ada7c59f3e7a49d927d79eaa7ea9f627b4a07a7cf9eea7859eea7389fbe80b9f167f89eda7c59ef670a9f0e7669f127f79d227d79d5e7549f6e787a07675d9d4a7f7a0567939eb67ad9d0e8009cc28769f2272a9dea8429db2752a07a7fe9d1683e9cc27079e3a81e9eca8039b7a7ad9dae8b69dda77a9da27a19d826fba0467a59f227ce9f7e8229c3a7bf9c0a7489e7a7db9e5e788a032749a03668d9f2a7359e5a74f9dc67f79e2a6e09df66f09e4e79d9ef681aa1967449cba7129f426c79cc27bf9e6a7889fba75b9cba6fd9fd278f9ee67659d1a6d79c5a7809caa7019d6e8769ca27a6a06278e9daa78d9e0e7bb9eae8009e4e6d59d9a75b9de67c29d0a7b99af271e9dae6b59dba7299fe27469e4675d9ea27639e627aba05a71f9dd67ba9cf685ba01a7a09d727ba9c667c89b267819e0a7769ce67819bb679b9e667879d2a7919ef27b2a01274f9ae27419d1279b9c027069c167859dbe7959d2e6d29db679f99fe8079e967019f9e6d59cd67519b627969efa71d9cae7509d067389d8e75c9d526ed9b7e7649b027759fda7699cea6f19e6e7d69e766ff9d9e6c49c227f69d3a7929b2e7f29b3a7a29fa670c9c3e7bf9c0e73e9e2e6819afe6af9dea7749ada71b9f1e6dc9d5a7c49d6e7159e767b89b9675d9dee7779a766f29e0a7a19b3a7d89ed27b99d367ab9d3e73b9d1669f9c0674d9cfa7419e226fd9aea7059c967589fce75f9c1e7049b9a72c9c2270c9c7e7889e4a75c99d67569d827669c0e7919bee7bd9e0a74e9ce67489e4a7ad9d6e79b9b8e7319a526be9b5276a9a9e72f9bae8239b2e7189e666a49ada6e199da7ad9c1a74c9cce7359a7a6649d0e70c9cee71e9c067369bc27259cce8039d1a7d89bd263d9f7e6d49afa7b09ece72e9b6a6bf99326b99c966fd9a227e69c8a6b49b4a72d9dda72a9bda7129c167499dce6889a3e70c9e7e6ec9afa6ae9d9a6d89abe7449d0a7929c8a71b9b526c89cc272e9aae7819e8a7629d1a6659b4a69b9b366f49b8a75f9e5e7cb9e0e7339b4e71498e26e29d1678a9cea6bb9d7a70c9db275a9bee6909c167259d9a7a699c66909af66759d0a6a09bc26a49bce74c9a6a7689a766fb9c9a72e9c7e70c9bee6d099666469d3271b9ace6e29c3a7639b1e73199c26fb9d1a71c9b0e6d39c526ac9b5e6879cf66579d7a78c9b627239bce6f59c627129cb6651985670a9c927cd9b9a71299a269f]

/-- `seqProd a n = (a + 1) * (a + 2) * ... * (a + n)`. -/
def seqProd (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => seqProd a n * (a + n + 1)

theorem seqProd_spec (a : ℕ) : ∀ n, Nat.factorial a * seqProd a n = Nat.factorial (a + n) := by
  intro n
  induction n with
  | zero => simp [seqProd]
  | succ n ih =>
    rw [seqProd, ← mul_assoc, ih, ← Nat.add_assoc, Nat.factorial_succ]
    ring

/-- Balanced product `(a + 1) * ... * (a + n)`. -/
def pr : ℕ → ℕ → ℕ → ℕ
  | 0, a, n => seqProd a n
  | d + 1, a, n => pr d a (n / 2) * pr d (a + n / 2) (n - n / 2)

theorem pr_spec : ∀ (d a n : ℕ), Nat.factorial a * pr d a n = Nat.factorial (a + n) := by
  intro d
  induction d with
  | zero => intro a n; exact seqProd_spec a n
  | succ d ih =>
    intro a n
    rw [pr, ← mul_assoc, ih, ih]
    congr 1
    omega

theorem pr_fact (d n : ℕ) : pr d 0 n = Nat.factorial n := by
  have := pr_spec d 0 n
  simpa using this

/-- The certified number of digits `1` of `k!`, read off the certificate. -/
def cAt (k : ℕ) : ℕ := ((CERT.getD (k / 1024) 0) >>> (14 * (k % 1024))) % 16384

/-- Check the certificate entries `k, k + 1, ..., k + n - 1`, where `f = k!`. -/
def go : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n + 1, k, f =>
    (match cc f with
      | some c => Nat.beq c (cAt k)
      | none => false) && go n (k + 1) (f * (k + 1))

theorem go_spec : ∀ (n k f : ℕ), go n k f = true → f = Nat.factorial k →
    ∀ i < n, (Nat.digits 10 (Nat.factorial (k + i))).count 1 = cAt (k + i) := by
  intro n
  induction n with
  | zero => intro k f _ _ i hi; omega
  | succ n ih =>
    intro k f h hf i hi
    simp only [go, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · cases hc : cc f with
      | none => rw [hc] at h1; exact absurd h1 (by simp)
      | some c =>
        rw [hc] at h1
        have h3 := cc_spec f c hc
        rw [hf] at h3
        rw [Nat.add_zero, h3]
        exact Nat.eq_of_beq_eq_true h1
    · have h3 := ih (k + 1) (f * (k + 1)) h2 (by rw [hf, Nat.factorial_succ]; ring) (i - 1)
        (by omega)
      rwa [show k + 1 + (i - 1) = k + i by omega] at h3

/-- The values `≤ 10000` among the first `k` certificate entries. -/
def S (k : ℕ) : Finset ℕ := (Finset.range 10001).filter (fun v => ∃ j < k, cAt j = v)

theorem S_succ (k : ℕ) : S (k + 1) = if cAt k < 10001 then insert (cAt k) (S k) else S k := by
  ext v
  split_ifs with h
  · simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hv, j, hj, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact Or.inr ⟨hv, j, hj, rfl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨hv, j, hj, rfl⟩)
      · exact ⟨h, k, Nat.lt_succ_self k, rfl⟩
      · exact ⟨hv, j, Nat.lt_succ_of_lt hj, rfl⟩
  · simp only [S, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hv, j, hj, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact ⟨hv, j, hj, rfl⟩
      · exact absurd hv h
    · rintro ⟨hv, j, hj, rfl⟩
      exact ⟨hv, j, Nat.lt_succ_of_lt hj, rfl⟩

/-- Count the distinct certificate entries `≤ 10000` with a bit mask. -/
def fin : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _, d => some d
  | n + 1, k, mask, d =>
    if Nat.beq (mask ||| (1 <<< cAt k)) 0 ||
        Nat.ble 20000 (if Nat.ble (cAt k) 10000 && !(Nat.testBit mask (cAt k)) then d + 1 else d)
    then none
    else fin n (k + 1) (mask ||| (1 <<< cAt k))
      (if Nat.ble (cAt k) 10000 && !(Nat.testBit mask (cAt k)) then d + 1 else d)

theorem fin_spec : ∀ (n k mask d r : ℕ), fin n k mask d = some r →
    (∀ v, mask.testBit v = true ↔ ∃ j < k, cAt j = v) → d = (S k).card →
    r = (S (k + n)).card := by
  intro n
  induction n with
  | zero =>
    intro k mask d r h _ hd
    simp only [fin, Option.some.injEq] at h
    rw [← h, hd, Nat.add_zero]
  | succ n ih =>
    intro k mask d r h hm hd
    rw [fin] at h
    have key : (if (Nat.ble (cAt k) 10000 && !(Nat.testBit mask (cAt k))) = true then d + 1
        else d) = (S (k + 1)).card := by
      rw [S_succ]
      by_cases h1 : cAt k ≤ 10000
      · have h1' : cAt k < 10001 := by omega
        have hb1 : Nat.ble (cAt k) 10000 = true := Nat.ble_eq_true_of_le h1
        by_cases h2 : mask.testBit (cAt k) = true
        · have hmem : cAt k ∈ S k := by
            obtain ⟨j, hj, hjc⟩ := (hm _).mp h2
            simp only [S, Finset.mem_filter, Finset.mem_range]
            exact ⟨h1', j, hj, hjc⟩
          rw [hb1, h2, if_pos h1', Finset.insert_eq_of_mem hmem, hd]
          simp
        · have hnm : cAt k ∉ S k := by
            intro hmem
            simp only [S, Finset.mem_filter, Finset.mem_range] at hmem
            exact h2 ((hm _).mpr hmem.2)
          have h2' : mask.testBit (cAt k) = false := by simpa using h2
          rw [hb1, h2', if_pos h1', Finset.card_insert_of_notMem hnm, hd]
          simp
      · have h1' : ¬ cAt k < 10001 := by omega
        have hb1 : Nat.ble (cAt k) 10000 = false := by
          rw [← Bool.not_eq_true, Nat.ble_eq]; exact h1
        rw [hb1, if_neg h1', hd]
        simp
    rw [key] at h
    split_ifs at h with hc
    have h3 := ih (k + 1) _ _ r h ?_ rfl
    · rwa [show k + 1 + n = k + (n + 1) by ring] at h3
    · intro v
      rw [Nat.testBit_or, Bool.or_eq_true, hm v, Nat.one_shiftLeft, Nat.testBit_two_pow]
      simp only [decide_eq_true_eq]
      constructor
      · rintro (⟨j, hj, rfl⟩ | rfl)
        · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
        · exact ⟨k, Nat.lt_succ_self k, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact Or.inl ⟨j, hj, rfl⟩
        · exact Or.inr rfl

set_option maxHeartbeats 0 in
def ck0 : go 3127 0 (pr 11 0 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck1 : go 1461 3127 (pr 11 0 3127) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck2 : go 943 4588 (pr 11 0 4588) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck3 : go 730 5531 (pr 11 0 5531) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck4 : go 730 6261 (pr 11 0 6261) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck5 : go 730 6991 (pr 11 0 6991) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck6 : go 730 7721 (pr 11 0 7721) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck7 : go 730 8451 (pr 11 0 8451) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck8 : go 424 9181 (pr 11 0 9181) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck9 : go 380 9605 (pr 11 0 9605) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck10 : go 380 9985 (pr 11 0 9985) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck11 : go 380 10365 (pr 11 0 10365) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck12 : go 380 10745 (pr 11 0 10745) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck13 : go 380 11125 (pr 11 0 11125) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck14 : go 380 11505 (pr 11 0 11505) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck15 : go 380 11885 (pr 11 0 11885) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck16 : go 380 12265 (pr 11 0 12265) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck17 : go 380 12645 (pr 11 0 12645) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck18 : go 380 13025 (pr 11 0 13025) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck19 : go 380 13405 (pr 11 0 13405) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck20 : go 380 13785 (pr 11 0 13785) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck21 : go 380 14165 (pr 11 0 14165) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck22 : go 380 14545 (pr 11 0 14545) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck23 : go 380 14925 (pr 11 0 14925) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck24 : go 380 15305 (pr 11 0 15305) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck25 : go 380 15685 (pr 11 0 15685) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck26 : go 380 16065 (pr 11 0 16065) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck27 : go 380 16445 (pr 11 0 16445) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck28 : go 380 16825 (pr 11 0 16825) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck29 : go 214 17205 (pr 11 0 17205) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck30 : go 200 17419 (pr 11 0 17419) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck31 : go 200 17619 (pr 11 0 17619) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck32 : go 200 17819 (pr 11 0 17819) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck33 : go 200 18019 (pr 11 0 18019) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck34 : go 200 18219 (pr 11 0 18219) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck35 : go 200 18419 (pr 11 0 18419) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck36 : go 200 18619 (pr 11 0 18619) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck37 : go 200 18819 (pr 11 0 18819) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck38 : go 200 19019 (pr 11 0 19019) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck39 : go 200 19219 (pr 11 0 19219) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck40 : go 200 19419 (pr 11 0 19419) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck41 : go 200 19619 (pr 11 0 19619) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck42 : go 200 19819 (pr 11 0 19819) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck43 : go 200 20019 (pr 11 0 20019) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck44 : go 200 20219 (pr 11 0 20219) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck45 : go 200 20419 (pr 11 0 20419) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck46 : go 200 20619 (pr 11 0 20619) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck47 : go 200 20819 (pr 11 0 20819) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck48 : go 200 21019 (pr 11 0 21019) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck49 : go 200 21219 (pr 11 0 21219) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck50 : go 200 21419 (pr 11 0 21419) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck51 : go 200 21619 (pr 11 0 21619) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck52 : go 200 21819 (pr 11 0 21819) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck53 : go 200 22019 (pr 11 0 22019) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck54 : go 200 22219 (pr 11 0 22219) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck55 : go 200 22419 (pr 11 0 22419) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck56 : go 200 22619 (pr 11 0 22619) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck57 : go 200 22819 (pr 11 0 22819) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck58 : go 200 23019 (pr 11 0 23019) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck59 : go 200 23219 (pr 11 0 23219) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck60 : go 200 23419 (pr 11 0 23419) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck61 : go 200 23619 (pr 11 0 23619) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck62 : go 200 23819 (pr 11 0 23819) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck63 : go 200 24019 (pr 11 0 24019) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck64 : go 200 24219 (pr 11 0 24219) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck65 : go 200 24419 (pr 11 0 24419) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck66 : go 200 24619 (pr 11 0 24619) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck67 : go 200 24819 (pr 11 0 24819) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck68 : go 200 25019 (pr 11 0 25019) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck69 : go 200 25219 (pr 11 0 25219) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck70 : go 200 25419 (pr 11 0 25419) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck71 : go 200 25619 (pr 11 0 25619) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck72 : go 200 25819 (pr 11 0 25819) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck73 : go 200 26019 (pr 11 0 26019) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck74 : go 200 26219 (pr 11 0 26219) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck75 : go 200 26419 (pr 11 0 26419) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck76 : go 200 26619 (pr 11 0 26619) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck77 : go 200 26819 (pr 11 0 26819) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck78 : go 200 27019 (pr 11 0 27019) = true := by decide +kernel
set_option maxHeartbeats 0 in
def ck79 : go 118 27219 (pr 11 0 27219) = true := by decide +kernel

theorem all (k : ℕ) (hk : k < 27337) :
    (Nat.digits 10 (Nat.factorial k)).count 1 = cAt k := by
  by_cases h0 : k < 3127
  · have h := go_spec _ _ _ ck0 (pr_fact 11 0) (k - 0) (by omega)
    rwa [show 0 + (k - 0) = k by omega] at h
  by_cases h1 : k < 4588
  · have h := go_spec _ _ _ ck1 (pr_fact 11 3127) (k - 3127) (by omega)
    rwa [show 3127 + (k - 3127) = k by omega] at h
  by_cases h2 : k < 5531
  · have h := go_spec _ _ _ ck2 (pr_fact 11 4588) (k - 4588) (by omega)
    rwa [show 4588 + (k - 4588) = k by omega] at h
  by_cases h3 : k < 6261
  · have h := go_spec _ _ _ ck3 (pr_fact 11 5531) (k - 5531) (by omega)
    rwa [show 5531 + (k - 5531) = k by omega] at h
  by_cases h4 : k < 6991
  · have h := go_spec _ _ _ ck4 (pr_fact 11 6261) (k - 6261) (by omega)
    rwa [show 6261 + (k - 6261) = k by omega] at h
  by_cases h5 : k < 7721
  · have h := go_spec _ _ _ ck5 (pr_fact 11 6991) (k - 6991) (by omega)
    rwa [show 6991 + (k - 6991) = k by omega] at h
  by_cases h6 : k < 8451
  · have h := go_spec _ _ _ ck6 (pr_fact 11 7721) (k - 7721) (by omega)
    rwa [show 7721 + (k - 7721) = k by omega] at h
  by_cases h7 : k < 9181
  · have h := go_spec _ _ _ ck7 (pr_fact 11 8451) (k - 8451) (by omega)
    rwa [show 8451 + (k - 8451) = k by omega] at h
  by_cases h8 : k < 9605
  · have h := go_spec _ _ _ ck8 (pr_fact 11 9181) (k - 9181) (by omega)
    rwa [show 9181 + (k - 9181) = k by omega] at h
  by_cases h9 : k < 9985
  · have h := go_spec _ _ _ ck9 (pr_fact 11 9605) (k - 9605) (by omega)
    rwa [show 9605 + (k - 9605) = k by omega] at h
  by_cases h10 : k < 10365
  · have h := go_spec _ _ _ ck10 (pr_fact 11 9985) (k - 9985) (by omega)
    rwa [show 9985 + (k - 9985) = k by omega] at h
  by_cases h11 : k < 10745
  · have h := go_spec _ _ _ ck11 (pr_fact 11 10365) (k - 10365) (by omega)
    rwa [show 10365 + (k - 10365) = k by omega] at h
  by_cases h12 : k < 11125
  · have h := go_spec _ _ _ ck12 (pr_fact 11 10745) (k - 10745) (by omega)
    rwa [show 10745 + (k - 10745) = k by omega] at h
  by_cases h13 : k < 11505
  · have h := go_spec _ _ _ ck13 (pr_fact 11 11125) (k - 11125) (by omega)
    rwa [show 11125 + (k - 11125) = k by omega] at h
  by_cases h14 : k < 11885
  · have h := go_spec _ _ _ ck14 (pr_fact 11 11505) (k - 11505) (by omega)
    rwa [show 11505 + (k - 11505) = k by omega] at h
  by_cases h15 : k < 12265
  · have h := go_spec _ _ _ ck15 (pr_fact 11 11885) (k - 11885) (by omega)
    rwa [show 11885 + (k - 11885) = k by omega] at h
  by_cases h16 : k < 12645
  · have h := go_spec _ _ _ ck16 (pr_fact 11 12265) (k - 12265) (by omega)
    rwa [show 12265 + (k - 12265) = k by omega] at h
  by_cases h17 : k < 13025
  · have h := go_spec _ _ _ ck17 (pr_fact 11 12645) (k - 12645) (by omega)
    rwa [show 12645 + (k - 12645) = k by omega] at h
  by_cases h18 : k < 13405
  · have h := go_spec _ _ _ ck18 (pr_fact 11 13025) (k - 13025) (by omega)
    rwa [show 13025 + (k - 13025) = k by omega] at h
  by_cases h19 : k < 13785
  · have h := go_spec _ _ _ ck19 (pr_fact 11 13405) (k - 13405) (by omega)
    rwa [show 13405 + (k - 13405) = k by omega] at h
  by_cases h20 : k < 14165
  · have h := go_spec _ _ _ ck20 (pr_fact 11 13785) (k - 13785) (by omega)
    rwa [show 13785 + (k - 13785) = k by omega] at h
  by_cases h21 : k < 14545
  · have h := go_spec _ _ _ ck21 (pr_fact 11 14165) (k - 14165) (by omega)
    rwa [show 14165 + (k - 14165) = k by omega] at h
  by_cases h22 : k < 14925
  · have h := go_spec _ _ _ ck22 (pr_fact 11 14545) (k - 14545) (by omega)
    rwa [show 14545 + (k - 14545) = k by omega] at h
  by_cases h23 : k < 15305
  · have h := go_spec _ _ _ ck23 (pr_fact 11 14925) (k - 14925) (by omega)
    rwa [show 14925 + (k - 14925) = k by omega] at h
  by_cases h24 : k < 15685
  · have h := go_spec _ _ _ ck24 (pr_fact 11 15305) (k - 15305) (by omega)
    rwa [show 15305 + (k - 15305) = k by omega] at h
  by_cases h25 : k < 16065
  · have h := go_spec _ _ _ ck25 (pr_fact 11 15685) (k - 15685) (by omega)
    rwa [show 15685 + (k - 15685) = k by omega] at h
  by_cases h26 : k < 16445
  · have h := go_spec _ _ _ ck26 (pr_fact 11 16065) (k - 16065) (by omega)
    rwa [show 16065 + (k - 16065) = k by omega] at h
  by_cases h27 : k < 16825
  · have h := go_spec _ _ _ ck27 (pr_fact 11 16445) (k - 16445) (by omega)
    rwa [show 16445 + (k - 16445) = k by omega] at h
  by_cases h28 : k < 17205
  · have h := go_spec _ _ _ ck28 (pr_fact 11 16825) (k - 16825) (by omega)
    rwa [show 16825 + (k - 16825) = k by omega] at h
  by_cases h29 : k < 17419
  · have h := go_spec _ _ _ ck29 (pr_fact 11 17205) (k - 17205) (by omega)
    rwa [show 17205 + (k - 17205) = k by omega] at h
  by_cases h30 : k < 17619
  · have h := go_spec _ _ _ ck30 (pr_fact 11 17419) (k - 17419) (by omega)
    rwa [show 17419 + (k - 17419) = k by omega] at h
  by_cases h31 : k < 17819
  · have h := go_spec _ _ _ ck31 (pr_fact 11 17619) (k - 17619) (by omega)
    rwa [show 17619 + (k - 17619) = k by omega] at h
  by_cases h32 : k < 18019
  · have h := go_spec _ _ _ ck32 (pr_fact 11 17819) (k - 17819) (by omega)
    rwa [show 17819 + (k - 17819) = k by omega] at h
  by_cases h33 : k < 18219
  · have h := go_spec _ _ _ ck33 (pr_fact 11 18019) (k - 18019) (by omega)
    rwa [show 18019 + (k - 18019) = k by omega] at h
  by_cases h34 : k < 18419
  · have h := go_spec _ _ _ ck34 (pr_fact 11 18219) (k - 18219) (by omega)
    rwa [show 18219 + (k - 18219) = k by omega] at h
  by_cases h35 : k < 18619
  · have h := go_spec _ _ _ ck35 (pr_fact 11 18419) (k - 18419) (by omega)
    rwa [show 18419 + (k - 18419) = k by omega] at h
  by_cases h36 : k < 18819
  · have h := go_spec _ _ _ ck36 (pr_fact 11 18619) (k - 18619) (by omega)
    rwa [show 18619 + (k - 18619) = k by omega] at h
  by_cases h37 : k < 19019
  · have h := go_spec _ _ _ ck37 (pr_fact 11 18819) (k - 18819) (by omega)
    rwa [show 18819 + (k - 18819) = k by omega] at h
  by_cases h38 : k < 19219
  · have h := go_spec _ _ _ ck38 (pr_fact 11 19019) (k - 19019) (by omega)
    rwa [show 19019 + (k - 19019) = k by omega] at h
  by_cases h39 : k < 19419
  · have h := go_spec _ _ _ ck39 (pr_fact 11 19219) (k - 19219) (by omega)
    rwa [show 19219 + (k - 19219) = k by omega] at h
  by_cases h40 : k < 19619
  · have h := go_spec _ _ _ ck40 (pr_fact 11 19419) (k - 19419) (by omega)
    rwa [show 19419 + (k - 19419) = k by omega] at h
  by_cases h41 : k < 19819
  · have h := go_spec _ _ _ ck41 (pr_fact 11 19619) (k - 19619) (by omega)
    rwa [show 19619 + (k - 19619) = k by omega] at h
  by_cases h42 : k < 20019
  · have h := go_spec _ _ _ ck42 (pr_fact 11 19819) (k - 19819) (by omega)
    rwa [show 19819 + (k - 19819) = k by omega] at h
  by_cases h43 : k < 20219
  · have h := go_spec _ _ _ ck43 (pr_fact 11 20019) (k - 20019) (by omega)
    rwa [show 20019 + (k - 20019) = k by omega] at h
  by_cases h44 : k < 20419
  · have h := go_spec _ _ _ ck44 (pr_fact 11 20219) (k - 20219) (by omega)
    rwa [show 20219 + (k - 20219) = k by omega] at h
  by_cases h45 : k < 20619
  · have h := go_spec _ _ _ ck45 (pr_fact 11 20419) (k - 20419) (by omega)
    rwa [show 20419 + (k - 20419) = k by omega] at h
  by_cases h46 : k < 20819
  · have h := go_spec _ _ _ ck46 (pr_fact 11 20619) (k - 20619) (by omega)
    rwa [show 20619 + (k - 20619) = k by omega] at h
  by_cases h47 : k < 21019
  · have h := go_spec _ _ _ ck47 (pr_fact 11 20819) (k - 20819) (by omega)
    rwa [show 20819 + (k - 20819) = k by omega] at h
  by_cases h48 : k < 21219
  · have h := go_spec _ _ _ ck48 (pr_fact 11 21019) (k - 21019) (by omega)
    rwa [show 21019 + (k - 21019) = k by omega] at h
  by_cases h49 : k < 21419
  · have h := go_spec _ _ _ ck49 (pr_fact 11 21219) (k - 21219) (by omega)
    rwa [show 21219 + (k - 21219) = k by omega] at h
  by_cases h50 : k < 21619
  · have h := go_spec _ _ _ ck50 (pr_fact 11 21419) (k - 21419) (by omega)
    rwa [show 21419 + (k - 21419) = k by omega] at h
  by_cases h51 : k < 21819
  · have h := go_spec _ _ _ ck51 (pr_fact 11 21619) (k - 21619) (by omega)
    rwa [show 21619 + (k - 21619) = k by omega] at h
  by_cases h52 : k < 22019
  · have h := go_spec _ _ _ ck52 (pr_fact 11 21819) (k - 21819) (by omega)
    rwa [show 21819 + (k - 21819) = k by omega] at h
  by_cases h53 : k < 22219
  · have h := go_spec _ _ _ ck53 (pr_fact 11 22019) (k - 22019) (by omega)
    rwa [show 22019 + (k - 22019) = k by omega] at h
  by_cases h54 : k < 22419
  · have h := go_spec _ _ _ ck54 (pr_fact 11 22219) (k - 22219) (by omega)
    rwa [show 22219 + (k - 22219) = k by omega] at h
  by_cases h55 : k < 22619
  · have h := go_spec _ _ _ ck55 (pr_fact 11 22419) (k - 22419) (by omega)
    rwa [show 22419 + (k - 22419) = k by omega] at h
  by_cases h56 : k < 22819
  · have h := go_spec _ _ _ ck56 (pr_fact 11 22619) (k - 22619) (by omega)
    rwa [show 22619 + (k - 22619) = k by omega] at h
  by_cases h57 : k < 23019
  · have h := go_spec _ _ _ ck57 (pr_fact 11 22819) (k - 22819) (by omega)
    rwa [show 22819 + (k - 22819) = k by omega] at h
  by_cases h58 : k < 23219
  · have h := go_spec _ _ _ ck58 (pr_fact 11 23019) (k - 23019) (by omega)
    rwa [show 23019 + (k - 23019) = k by omega] at h
  by_cases h59 : k < 23419
  · have h := go_spec _ _ _ ck59 (pr_fact 11 23219) (k - 23219) (by omega)
    rwa [show 23219 + (k - 23219) = k by omega] at h
  by_cases h60 : k < 23619
  · have h := go_spec _ _ _ ck60 (pr_fact 11 23419) (k - 23419) (by omega)
    rwa [show 23419 + (k - 23419) = k by omega] at h
  by_cases h61 : k < 23819
  · have h := go_spec _ _ _ ck61 (pr_fact 11 23619) (k - 23619) (by omega)
    rwa [show 23619 + (k - 23619) = k by omega] at h
  by_cases h62 : k < 24019
  · have h := go_spec _ _ _ ck62 (pr_fact 11 23819) (k - 23819) (by omega)
    rwa [show 23819 + (k - 23819) = k by omega] at h
  by_cases h63 : k < 24219
  · have h := go_spec _ _ _ ck63 (pr_fact 11 24019) (k - 24019) (by omega)
    rwa [show 24019 + (k - 24019) = k by omega] at h
  by_cases h64 : k < 24419
  · have h := go_spec _ _ _ ck64 (pr_fact 11 24219) (k - 24219) (by omega)
    rwa [show 24219 + (k - 24219) = k by omega] at h
  by_cases h65 : k < 24619
  · have h := go_spec _ _ _ ck65 (pr_fact 11 24419) (k - 24419) (by omega)
    rwa [show 24419 + (k - 24419) = k by omega] at h
  by_cases h66 : k < 24819
  · have h := go_spec _ _ _ ck66 (pr_fact 11 24619) (k - 24619) (by omega)
    rwa [show 24619 + (k - 24619) = k by omega] at h
  by_cases h67 : k < 25019
  · have h := go_spec _ _ _ ck67 (pr_fact 11 24819) (k - 24819) (by omega)
    rwa [show 24819 + (k - 24819) = k by omega] at h
  by_cases h68 : k < 25219
  · have h := go_spec _ _ _ ck68 (pr_fact 11 25019) (k - 25019) (by omega)
    rwa [show 25019 + (k - 25019) = k by omega] at h
  by_cases h69 : k < 25419
  · have h := go_spec _ _ _ ck69 (pr_fact 11 25219) (k - 25219) (by omega)
    rwa [show 25219 + (k - 25219) = k by omega] at h
  by_cases h70 : k < 25619
  · have h := go_spec _ _ _ ck70 (pr_fact 11 25419) (k - 25419) (by omega)
    rwa [show 25419 + (k - 25419) = k by omega] at h
  by_cases h71 : k < 25819
  · have h := go_spec _ _ _ ck71 (pr_fact 11 25619) (k - 25619) (by omega)
    rwa [show 25619 + (k - 25619) = k by omega] at h
  by_cases h72 : k < 26019
  · have h := go_spec _ _ _ ck72 (pr_fact 11 25819) (k - 25819) (by omega)
    rwa [show 25819 + (k - 25819) = k by omega] at h
  by_cases h73 : k < 26219
  · have h := go_spec _ _ _ ck73 (pr_fact 11 26019) (k - 26019) (by omega)
    rwa [show 26019 + (k - 26019) = k by omega] at h
  by_cases h74 : k < 26419
  · have h := go_spec _ _ _ ck74 (pr_fact 11 26219) (k - 26219) (by omega)
    rwa [show 26219 + (k - 26219) = k by omega] at h
  by_cases h75 : k < 26619
  · have h := go_spec _ _ _ ck75 (pr_fact 11 26419) (k - 26419) (by omega)
    rwa [show 26419 + (k - 26419) = k by omega] at h
  by_cases h76 : k < 26819
  · have h := go_spec _ _ _ ck76 (pr_fact 11 26619) (k - 26619) (by omega)
    rwa [show 26619 + (k - 26619) = k by omega] at h
  by_cases h77 : k < 27019
  · have h := go_spec _ _ _ ck77 (pr_fact 11 26819) (k - 26819) (by omega)
    rwa [show 26819 + (k - 26819) = k by omega] at h
  by_cases h78 : k < 27219
  · have h := go_spec _ _ _ ck78 (pr_fact 11 27019) (k - 27019) (by omega)
    rwa [show 27019 + (k - 27019) = k by omega] at h
  by_cases h79 : k < 27337
  · have h := go_spec _ _ _ ck79 (pr_fact 11 27219) (k - 27219) (by omega)
    rwa [show 27219 + (k - 27219) = k by omega] at h
  omega

set_option maxHeartbeats 0 in
theorem fin_val : fin 27337 0 0 0 = some 9255 := by decide +kernel

end OMA.A072124

open OMA.A072124 in
theorem OMA.solution : OMA.R_oeis_a072124_R1.H1 := by
  unfold OMA.R_oeis_a072124_R1.H1
  have h := fin_spec 27337 0 0 0 9255 fin_val (by intro v; simp) (by simp [S])
  have hS : (Finset.range 10001 ∩ (Finset.range 27337).image fun k =>
      (Nat.digits 10 (Nat.factorial k)).count 1) = S (0 + 27337) := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_image, S, Finset.mem_filter]
    constructor
    · rintro ⟨hv, k, hk, rfl⟩
      exact ⟨hv, k, by omega, (all k hk).symm⟩
    · rintro ⟨hv, j, hj, rfl⟩
      exact ⟨hv, j, by omega, all j (by omega)⟩
  rw [hS, ← h]
