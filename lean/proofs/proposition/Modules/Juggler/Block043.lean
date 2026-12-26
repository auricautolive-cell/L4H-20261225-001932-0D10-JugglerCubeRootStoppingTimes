import Juggler.Descent

namespace Juggler.Block043

private theorem checked1 : oddBlock 11 352257 = true := by decide +kernel
private theorem checked2 : oddBlock 11 354305 = true := by decide +kernel
private theorem checked3 : oddBlock 11 356353 = true := by decide +kernel
private theorem checked4 : oddBlock 11 358401 = true := by decide +kernel

theorem covered (i : Nat) (lo : 352257 ≤ i) (hi : i < 360449) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 356353
  ·
    by_cases cut1_2 : i < 354305
    ·
      exact oddBlockSound 11 352257 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 354305 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 358401
    ·
      exact oddBlockSound 11 356353 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 358401 checked4 i (by omega) (by omega)

end Juggler.Block043
