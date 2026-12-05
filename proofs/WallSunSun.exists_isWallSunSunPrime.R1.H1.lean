import OMAReductions.R_WallSunSun_exists_isWallSunSunPrime_R1
-- Credit: @LordMike
-- H1 here is WallSunSun.infinite_isWallSunSunPrime.R1.H2 character for character; as in its merged
-- proof by @ppleskov, it is proved inside the reduction file itself (transfer_proved, by @Pixelstorm44).

theorem OMA.solution : OMA.R_WallSunSun_exists_isWallSunSunPrime_R1.H1 :=
  OMA.R_WallSunSun_exists_isWallSunSunPrime_R1.transfer_proved
