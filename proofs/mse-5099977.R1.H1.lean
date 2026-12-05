import OMAReductions.R_mse_5099977_R1
import Mathlib.Tactic

-- Step mse-5099977.R1.H1: hypothesis H1 of reduction mse-5099977.R1
-- Credit: @prathameshnium. Kernel-checked finite verification (decide +kernel): for every n in range, witnesses
-- (k) packed 7 bits per n into one natural number, each checked by `decide`.

namespace PolyH1_mse_5099977

/-- The target property. -/
def P (n : ℕ) : Prop := ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n + k).Prime ∧ (n * k + 1).Prime

/-- `noDiv p f d = true` means no `m` with `d ≤ m` and `m * m ≤ p` divides `p` (fuel `f`). -/
def noDiv (p : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | f + 1, d => Nat.blt p (d * d) || (!(Nat.beq (p % d) 0) && noDiv p f (d + 1))

theorem noDiv_sound (p : Nat) : ∀ f d, noDiv p f d = true →
    ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p := by
  intro f
  induction f with
  | zero => intro d h; simp [noDiv] at h
  | succ f ih =>
    intro d h m hdm hmm hdvd
    simp only [noDiv, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      Nat.blt_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rcases Nat.eq_or_lt_of_le hdm with h | h
      · subst h
        have : p % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
        simp [this] at h1
      · exact ih (d + 1) h2 m h hmm hdvd

/-- Trial-division primality test. -/
def isPrimeB (p : Nat) : Bool := Nat.ble 2 p && noDiv p p 2

theorem isPrimeB_sound (p : Nat) (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h2, hnd⟩ := h
  by_contra hnp
  have hne : p ≠ 1 := by omega
  have hmp := Nat.minFac_prime hne
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  exact noDiv_sound p p 2 hnd p.minFac hmp.two_le (by simpa [sq] using hsq) (Nat.minFac_dvd p)


/-- The check for one `n`, with the witnesses unpacked from `f`. -/
def ok (n f : ℕ) : Bool := decide (1 ≤ (f / 1 % 128)) && decide ((f / 1 % 128) ≤ n) && isPrimeB (n + (f / 1 % 128)) && isPrimeB (n * (f / 1 % 128) + 1)

theorem ok_sound {n f : ℕ} (h : ok n f = true) : P n := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  exact ⟨(f / 1 % 128), h0, h1, isPrimeB_sound _ h2, isPrimeB_sound _ h3⟩

def go : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, n, w => ok n (w % 128) && go k (n + 1) (w / 128)

theorem go_sound : ∀ k n w, go k n w = true → ∀ m, n ≤ m → m < n + k → P m
  | 0, _, _, _, m, h1, h2 => by omega
  | k + 1, n, w, h, m, h1, h2 => by
    simp only [go, Bool.and_eq_true] at h
    by_cases hmn : m = n
    · subst hmn; exact ok_sound h.1
    · exact go_sound k (n + 1) (w / 128) h.2 m (by omega) (by omega)

def W : ℕ := 9171839204653347199432580342325869301701776363136753616338888288942023541188910306935666196373866943296741148510511808829334591920222200485443014791240475483725510204777779026385327459593015794835911717391669459164796897933995108346814020251519400274585576596575904460801108769701648192993525939834751855099629417852691974071719541564376832093572583187717342892435113320116820903443605368266239913996175209907070257733358576211882747478430407190067783965595592358651806635006560319529370850522057545622553710811821396030174967785358361550370532636461434749450353498802005498445140429264557544459663902360300069849190015451623540856166076201116923389874346207245466962374129402137983027051443946817399791552864750432494560953100321018994267275101644868342496022946441126397014871304025206557266412036354920677267650358775491746963972761826895097142796117213115905935966916688932557092648053331691139216925149720127356382831593558233210430930997765193038695060379293419601218755228158241327835737080620810953923731658839240748587067133238026746077250461390931430449631174804489932872653075357995994937360415132639394516659555743373029012133761802387316064560473514400657409080750408201267721415245667178071766657114257933241137030911106864937253853403277169635648612810033835823878284271621197368414997656561557936266523161539727327973487181944095945366893910475297272518366826540104879396249344234108324474505600125615947160600392957681859307166759689110329596188072206066935477968217332846672691938838972769800449380329206519787287948845886793147575061523746407438601607553850781715397376115391432777968740702225113037590139447616598608208437120175245736583250764658360101615982854086814992159900930375635519604046217437317380597124752450473105241270015144906560177123130946123028779554168267534867658868432460190453986093604970586848213906810321787475745234836508155146955961285182743405010522644685391495093484241828795294604971736611904410503159840328889385236785168842166351296811660526555677414436864642998670615547610644663331026072839698244365097319348948812015553396367127365457238262191329657089

theorem cert : go 999 2 W = true := by decide +kernel

theorem solution' : OMA.R_mse_5099977_R1.H1 := by
  intro n h1 h2
  exact go_sound 999 2 W cert n (by omega) (by omega)

end PolyH1_mse_5099977

theorem OMA.solution : OMA.R_mse_5099977_R1.H1 := PolyH1_mse_5099977.solution'
