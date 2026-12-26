import Juggler.Descent

namespace Juggler.Block127

private theorem checked1 : oddBlock 11 1040385 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1042433 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1044481 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1046529 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1040385 ≤ i) (hi : i < 1048577) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1044481
  ·
    by_cases cut1_2 : i < 1042433
    ·
      exact oddBlockSound 11 1040385 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1042433 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1046529
    ·
      exact oddBlockSound 11 1044481 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1046529 checked4 i (by omega) (by omega)

end Juggler.Block127
