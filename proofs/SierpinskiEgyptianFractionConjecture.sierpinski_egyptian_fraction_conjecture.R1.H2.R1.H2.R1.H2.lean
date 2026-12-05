import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R1_H2_R1



namespace OMA.Mod13Poly

def evaluate : List ℕ → ℕ → ℕ
  | [], _k => 0
  | a::p, k => a+k*evaluate p k

def plus : List ℕ → List ℕ → List ℕ
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::plus p q

def times : List ℕ → List ℕ → List ℕ
  | [], _q => []
  | a::p, q => plus (q.map (a*·)) (0::times p q)

lemma evaluate_plus (p q : List ℕ) (k : ℕ) :
    evaluate (plus p q) k = evaluate p k+evaluate q k := by
  induction p generalizing q with
  | nil => simp [plus,evaluate]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,evaluate]
    | cons b q => simp only [plus,evaluate,ih]; ring

lemma evaluate_scale (a : ℕ) (p : List ℕ) (k : ℕ) :
    evaluate (p.map (a*·)) k = a*evaluate p k := by
  induction p with
  | nil => simp [evaluate]
  | cons b p ih => simp only [List.map_cons,evaluate,ih]; ring

lemma evaluate_times (p q : List ℕ) (k : ℕ) :
    evaluate (times p q) k = evaluate p k*evaluate q k := by
  induction p with
  | nil => simp [times,evaluate]
  | cons a p ih =>
    simp only [times,evaluate_plus,evaluate_scale,evaluate,ih]
    ring

lemma evaluate_positive {p : List ℕ} (h : 0<p.headD 0) (k : ℕ) :
    0<evaluate p k := by
  cases p with
  | nil => simp at h
  | cons a p =>
    have ha : 0<a := by simpa using h
    exact ha.trans_le (Nat.le_add_right a (k*evaluate p k))

def certifies (n x y z : List ℕ) : Bool :=
  decide (0<n.headD 0 ∧ 0<x.headD 0 ∧ 0<y.headD 0 ∧ 0<z.headD 0) &&
  decide (times [5] (times (times x y) z) =
    times n (plus (plus (times y z) (times x z)) (times x y)))

lemma certificate_sound (P : ℕ → Prop)
    (cert : ∀ n x y z : ℕ, 0<n → 0<x → 0<y → 0<z →
      5*x*y*z=n*(y*z+x*z+x*y) → P n)
    (n x y z : List ℕ) (h : certifies n x y z = true) (k : ℕ) : P (evaluate n k) := by
  have hg := Bool.and_eq_true_iff.mp h
  have hp : 0<n.headD 0 ∧ 0<x.headD 0 ∧ 0<y.headD 0 ∧ 0<z.headD 0 := of_decide_eq_true hg.1
  have he : times [5] (times (times x y) z) =
      times n (plus (plus (times y z) (times x z)) (times x y)) := of_decide_eq_true hg.2
  apply cert (evaluate n k) (evaluate x k) (evaluate y k) (evaluate z k)
    (evaluate_positive hp.1 k) (evaluate_positive hp.2.1 k)
    (evaluate_positive hp.2.2.1 k) (evaluate_positive hp.2.2.2 k)
  have h5 : evaluate [5] k = 5 := by simp [evaluate]
  have hvalue := congrArg (fun p => evaluate p k) he
  simpa only [evaluate_times,evaluate_plus,h5,Nat.mul_assoc,Nat.add_assoc] using hvalue


lemma family_of (P : ℕ → Prop)
    (cert : ∀ n x y z : ℕ, 0<n → 0<x → 0<y → 0<z →
      5*x*y*z=n*(y*z+x*z+x*y) → P n) (k r : ℕ) (x y z : List ℕ)
    (h : certifies [r, 16380] x y z = true) : P (16380 * k + r) := by
  have h2 := certificate_sound P cert [r, 16380] x y z h k
  simpa [evaluate,Nat.add_comm,Nat.mul_comm] using h2















lemma outside_thirteen (P : ℕ → Prop)
    (cert : ∀ n x y z : ℕ, 0<n → 0<x → 0<y → 0<z →
      5*x*y*z=n*(y*z+x*z+x*y) → P n) (p : ℕ) (hp : p.Prime)
    (h180 : p%180=1) (hbig : 18001<p) (h7 : p%7=1) (h13 : p%13≠1) : P p := by
  have h1260 : p%1260=1 := by omega
  let k := p/1260
  let t := k/13
  have hlt : k%13<13 := Nat.mod_lt _ (by decide)
  have hform : p=16380*t+1260*(k%13)+1 := by dsimp [t,k]; omega
  interval_cases hj : k%13
  · have h : p%13=1 := by omega
    exact (h13 h).elim
  · have hd : 13 ∣ p := by omega
    have he := ((Nat.dvd_prime hp).mp hd).resolve_left (by decide : ¬ (13:ℕ)=1)
    omega


  · have he : p=16380*t+2521 := by omega
    rw [he]
    exact family_of P cert t 2521 [507,3276] [98319,1274112,4127760] [1278147,16563456,53660880] (by decide +kernel)


  · have he : p=16380*t+3781 := by omega
    rw [he]
    exact family_of P cert t 3781 [776,3360] [1467028,12707520,27518400] [30248,131040] (by decide +kernel)


  · have he : p=16380*t+5041 := by omega
    rw [he]
    exact family_of P cert t 5041 [45742034,297260964,482947920] [1014,3276] [176943,1146600,1857492] (by decide +kernel)


  · have he : p=16380*t+6301 := by omega
    rw [he]
    exact family_of P cert t 6301 [389086750,2022926724,2629383120] [1274,3276] [116375,601776,777924] (by decide +kernel)


  · have he : p=16380*t+7561 := by omega
    rw [he]
    exact family_of P cert t 7561 [388748815,1684352124,1824469920] [1547,3276] [67235,288036,308448] (by decide +kernel)


  · have he : p=16380*t+8821 := by omega
    rw [he]
    exact family_of P cert t 8821 [1385020494,5143775364,4775818320] [1768,3276] [821304,3046932,2825928] (by decide +kernel)


  · have he : p=16380*t+10081 := by omega
    rw [he]
    exact family_of P cert t 10081 [2024,3276] [523204,1696926,1375920] [10548839048,51353585052,83332594800,45075139200] (by decide +kernel)


  · have he : p=16380*t+11341 := by omega
    rw [he]
    exact family_of P cert t 11341 [4475918447,12929287644,9336993120] [2275,3276] [758975,2189124,1578528] (by decide +kernel)


  · have he : p=16380*t+12601 := by omega
    rw [he]
    exact family_of P cert t 12601 [2522,3276] [3666891,9529758,6191640] [95339166,247773708,160982640] (by decide +kernel)


  · have he : p=16380*t+13861 := by omega
    rw [he]
    exact family_of P cert t 13861 [2651359802,6266395044,3702600720] [2782,3276] [787199,1857240,1095444] (by decide +kernel)


  · have he : p=16380*t+15121 := by omega
    rw [he]
    exact family_of P cert t 15121 [868852660,1882386324,1019556720] [3042,3276] [517140,1117116,603288] (by decide +kernel)





end OMA.Mod13Poly

theorem OMA.solution :
    OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro p hp h180 hbig _ _ _ _ _ _ h7 h13
  exact OMA.Mod13Poly.outside_thirteen SierpinskiEgyptianFractionConjecture.HasSierpinskiDecomposition
    (fun n x y z hn hx hy hz h =>
      OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1.decomposition_of_identity
        hn hx hy hz h) p hp h180 hbig h7 h13
