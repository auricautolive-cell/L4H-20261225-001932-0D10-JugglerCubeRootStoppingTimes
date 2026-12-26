import Juggler.Descent

namespace Juggler.Block052

private theorem checked1 : oddBlock 11 425985 = true := by decide +kernel
private theorem checked2 : oddBlock 11 428033 = true := by decide +kernel
private theorem checked3 : oddBlock 11 430081 = true := by decide +kernel
private theorem checked4 : oddBlock 11 432129 = true := by decide +kernel

theorem covered (i : Nat) (lo : 425985 ≤ i) (hi : i < 434177) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 430081
  ·
    by_cases cut1_2 : i < 428033
    ·
      exact oddBlockSound 11 425985 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 428033 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 432129
    ·
      exact oddBlockSound 11 430081 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 432129 checked4 i (by omega) (by omega)

end Juggler.Block052
