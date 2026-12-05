import OMAReductions.R_oeis_a283929_R1

open OMA.S_oeis_a283929

private def W : ℕ := 1328061434253593360515212476195723872810211990328634724166856661404871243009350234443104653452872530657033079771689962885837725426940911534754616010797182611680832452641622138622401402718709105656345515461898052584404237524559696504237581959308207691639972331003528763283085052673272881681969778803928404622018486315652074441067321097315321035897320532760379501854817740349054170736854560117814990101713358272717286806288699319172479940856146703394786376495475381381184961308261028427416960279784048116811661395084796007530755750577162257257533983664011444530484168361591729843780543934864419173180037762266489590304609126669807880184647700322169480162475336144944370925517970801290689190185991154879157945530587103605244252830779717272175880943717485405471805924558276450681495553365732829413767118373388838265691111534997660162551749435852968749901692490680317744239683449207857724692661974417212747956990894206425045788725211975445703604791917099035720514513061939199406881688829145680243018173237598781063676389938787473733893899552882192956966772911447910834731786530346655330376569171648716773676705243413696162131420462453427251056639147649869514042035993141039742144182324801656249381510924918165819271021795737436639781824866835957002926358184583768719010472926157874789857219816937081848352219941706666972547946305675166182776611539766460031704970621769343446520122460247391409345371229523566304196953654363500754965854920082990122204659712

private def getP (n : ℕ) : ℕ := (W >>> (16 * n)) &&& 255
private def getQ (n : ℕ) : ℕ := (W >>> (16 * n + 8)) &&& 255

private def noDivFrom (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    if Nat.blt n (d * d) then true
    else if Nat.beq (n % d) 0 then false
    else noDivFrom n (d + 1) fuel'

private def isPrimeB (n : ℕ) : Bool :=
  if Nat.blt n 2 then false else noDivFrom n 2 18

private lemma noDivFrom_sound (n d fuel : ℕ) (hd : 2 ≤ d)
    (h : noDivFrom n d fuel = true) :
    ∀ k, d ≤ k → k < d + fuel → k * k ≤ n → ¬ (k ∣ n) := by
  induction fuel generalizing d with
  | zero => intro k h1 h2; omega
  | succ fuel' ih =>
    intro k hk1 hk2 hsq hdvd
    unfold noDivFrom at h
    by_cases hlt : n < d * d
    · nlinarith
    · have hblt : Nat.blt n (d * d) = false := by
        cases hb : Nat.blt n (d * d)
        · rfl
        · exact absurd (Nat.blt_eq.mp hb) hlt
      rw [hblt] at h
      by_cases hmod : n % d = 0
      · have hbeq : Nat.beq (n % d) 0 = true := Nat.beq_eq.mpr hmod
        rw [hbeq] at h; simp at h
      · have hbeq : Nat.beq (n % d) 0 = false := by
          cases hb : Nat.beq (n % d) 0
          · rfl
          · exact absurd (Nat.beq_eq.mp hb) hmod
        rw [hbeq] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        rcases eq_or_lt_of_le hk1 with rfl | hgt
        · exact hmod (Nat.dvd_iff_mod_eq_zero.mp hdvd)
        · exact ih (d + 1) (by omega) h k (by omega) (by omega) hsq hdvd

private lemma isPrime_of_isPrimeB {n : ℕ} (hle : n < 324) (h : isPrimeB n = true) : n.Prime := by
  unfold isPrimeB at h
  by_cases h2 : n < 2
  · have : Nat.blt n 2 = true := by rw [Nat.blt_eq]; simpa using h2
    rw [this] at h; simp at h
  · have hblt : Nat.blt n 2 = false := by
      cases hb : Nat.blt n 2
      · rfl
      · exact absurd (Nat.blt_eq.mp hb) h2
    rw [hblt] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [Nat.prime_def_lt']
    refine ⟨by omega, fun m hm1 hm2 hdvd => ?_⟩
    by_cases hsq : m * m ≤ n
    · have hmlt : m < 20 := by nlinarith
      exact noDivFrom_sound n 2 18 (by omega) h m hm1 hmlt hsq hdvd
    · obtain ⟨k, hk⟩ := hdvd
      have hk_dvd : k ∣ n := ⟨m, by rw [mul_comm]; exact hk⟩
      have hk2 : 2 ≤ k := by
        rcases k with _ | _ | k
        · simp at hk; omega
        · simp at hk; omega
        · omega
      have hksq : k * k ≤ n := by nlinarith
      have hklt : k < 20 := by nlinarith
      exact noDivFrom_sound n 2 18 (by omega) h k hk2 hklt hksq hk_dvd

private def checkOne (n : ℕ) : Bool :=
  let p := getP n
  let q := getQ n
  let t := n - p * q
  Nat.blt p q && Nat.beq (t + p * q) n &&
    isPrimeB p && isPrimeB q && isPrimeB t && (isPrimeB (t - 2) || isPrimeB (t + 2))

private def checkRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => checkOne lo && checkRange (lo + 1) len

private lemma checkRange_sound : ∀ len lo, checkRange lo len = true →
    ∀ n, lo ≤ n → n < lo + len → checkOne n = true := by
  intro len
  induction len with
  | zero => intro lo _ n h1 h2; omega
  | succ len ih =>
    intro lo h n h1 h2
    unfold checkRange at h
    rw [Bool.and_eq_true] at h
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · exact h.1
    · exact ih (lo + 1) h.2 n (by omega) (by omega)

private lemma all_ok : checkRange 31 270 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a283929_R1.H1 := by
  intro n hle hgt
  have hok := checkRange_sound 270 31 all_ok n (by omega) (by omega)
  unfold checkOne at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨hpq, hsum⟩, hpB⟩, hqB⟩, htB⟩, htwin⟩
  set p := getP n
  set q := getQ n
  set t := n - p * q
  have hp_le : p < 324 := by
    have : p ≤ 255 := by dsimp [p, getP]; exact Nat.and_le_right
    omega
  have hq_le : q < 324 := by
    have : q ≤ 255 := by dsimp [q, getQ]; exact Nat.and_le_right
    omega
  have ht_le : t < 324 := by omega
  refine ⟨t, p, q, isPrime_of_isPrimeB ht_le htB, ?_, isPrime_of_isPrimeB hp_le hpB,
    isPrime_of_isPrimeB hq_le hqB, hpq, hsum⟩
  rcases htwin with h1 | h2
  · exact Or.inl (isPrime_of_isPrimeB (by omega) h1)
  · exact Or.inr (isPrime_of_isPrimeB (by omega) h2)
