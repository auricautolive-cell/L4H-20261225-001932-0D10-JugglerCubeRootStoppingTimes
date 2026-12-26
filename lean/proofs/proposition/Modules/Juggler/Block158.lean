import Juggler.Descent

namespace Juggler.Block158

private theorem checked1 : oddBlock 11 1294337 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1296385 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1298433 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1300481 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1294337 ≤ i) (hi : i < 1302529) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1298433
  ·
    by_cases cut1_2 : i < 1296385
    ·
      exact oddBlockSound 11 1294337 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1296385 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1300481
    ·
      exact oddBlockSound 11 1298433 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1300481 checked4 i (by omega) (by omega)

end Juggler.Block158
