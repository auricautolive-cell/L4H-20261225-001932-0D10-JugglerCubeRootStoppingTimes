import Juggler.Descent

namespace Juggler.Block405

private theorem checked1 : oddBlock 11 3317761 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3319809 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3321857 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3323905 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3317761 ≤ i) (hi : i < 3325953) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3321857
  ·
    by_cases cut1_2 : i < 3319809
    ·
      exact oddBlockSound 11 3317761 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3319809 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3323905
    ·
      exact oddBlockSound 11 3321857 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3323905 checked4 i (by omega) (by omega)

end Juggler.Block405
