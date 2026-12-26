import Juggler.Descent

namespace Juggler.Block177

private theorem checked1 : oddBlock 11 1449985 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1452033 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1454081 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1456129 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1449985 ≤ i) (hi : i < 1458177) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1454081
  ·
    by_cases cut1_2 : i < 1452033
    ·
      exact oddBlockSound 11 1449985 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1452033 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1456129
    ·
      exact oddBlockSound 11 1454081 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1456129 checked4 i (by omega) (by omega)

end Juggler.Block177
