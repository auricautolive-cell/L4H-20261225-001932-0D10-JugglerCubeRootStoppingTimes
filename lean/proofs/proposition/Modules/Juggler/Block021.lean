import Juggler.Descent

namespace Juggler.Block021

private theorem checked1 : oddBlock 11 172033 = true := by decide +kernel
private theorem checked2 : oddBlock 11 174081 = true := by decide +kernel
private theorem checked3 : oddBlock 11 176129 = true := by decide +kernel
private theorem checked4 : oddBlock 11 178177 = true := by decide +kernel

theorem covered (i : Nat) (lo : 172033 ≤ i) (hi : i < 180225) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 176129
  ·
    by_cases cut1_2 : i < 174081
    ·
      exact oddBlockSound 11 172033 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 174081 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 178177
    ·
      exact oddBlockSound 11 176129 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 178177 checked4 i (by omega) (by omega)

end Juggler.Block021
