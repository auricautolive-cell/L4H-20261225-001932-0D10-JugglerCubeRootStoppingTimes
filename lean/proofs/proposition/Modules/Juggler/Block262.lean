import Juggler.Descent

namespace Juggler.Block262

private theorem checked1 : oddBlock 11 2146305 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2148353 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2150401 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2152449 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2146305 ≤ i) (hi : i < 2154497) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2150401
  ·
    by_cases cut1_2 : i < 2148353
    ·
      exact oddBlockSound 11 2146305 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2148353 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2152449
    ·
      exact oddBlockSound 11 2150401 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2152449 checked4 i (by omega) (by omega)

end Juggler.Block262
