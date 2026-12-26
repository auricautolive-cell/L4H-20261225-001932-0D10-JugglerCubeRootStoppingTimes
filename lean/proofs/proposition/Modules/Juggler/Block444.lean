import Juggler.Descent

namespace Juggler.Block444

private theorem checked1 : oddBlock 11 3637249 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3639297 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3641345 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3643393 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3637249 ≤ i) (hi : i < 3645441) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3641345
  ·
    by_cases cut1_2 : i < 3639297
    ·
      exact oddBlockSound 11 3637249 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3639297 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3643393
    ·
      exact oddBlockSound 11 3641345 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3643393 checked4 i (by omega) (by omega)

end Juggler.Block444
