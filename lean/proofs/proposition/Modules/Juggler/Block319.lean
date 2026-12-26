import Juggler.Descent

namespace Juggler.Block319

private theorem checked1 : oddBlock 11 2613249 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2615297 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2617345 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2619393 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2613249 ≤ i) (hi : i < 2621441) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2617345
  ·
    by_cases cut1_2 : i < 2615297
    ·
      exact oddBlockSound 11 2613249 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2615297 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2619393
    ·
      exact oddBlockSound 11 2617345 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2619393 checked4 i (by omega) (by omega)

end Juggler.Block319
