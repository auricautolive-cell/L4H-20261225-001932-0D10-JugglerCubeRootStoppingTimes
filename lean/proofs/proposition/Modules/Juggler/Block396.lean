import Juggler.Descent

namespace Juggler.Block396

private theorem checked1 : oddBlock 11 3244033 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3246081 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3248129 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3250177 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3244033 ≤ i) (hi : i < 3252225) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3248129
  ·
    by_cases cut1_2 : i < 3246081
    ·
      exact oddBlockSound 11 3244033 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3246081 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3250177
    ·
      exact oddBlockSound 11 3248129 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3250177 checked4 i (by omega) (by omega)

end Juggler.Block396
