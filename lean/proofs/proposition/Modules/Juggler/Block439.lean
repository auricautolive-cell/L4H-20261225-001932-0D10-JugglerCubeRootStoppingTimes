import Juggler.Descent

namespace Juggler.Block439

private theorem checked1 : oddBlock 11 3596289 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3598337 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3600385 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3602433 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3596289 ≤ i) (hi : i < 3604481) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3600385
  ·
    by_cases cut1_2 : i < 3598337
    ·
      exact oddBlockSound 11 3596289 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3598337 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3602433
    ·
      exact oddBlockSound 11 3600385 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3602433 checked4 i (by omega) (by omega)

end Juggler.Block439
