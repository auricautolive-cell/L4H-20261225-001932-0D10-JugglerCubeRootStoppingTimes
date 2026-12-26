import Juggler.Descent

namespace Juggler.Block428

private theorem checked1 : oddBlock 11 3506177 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3508225 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3510273 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3512321 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3506177 ≤ i) (hi : i < 3514369) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3510273
  ·
    by_cases cut1_2 : i < 3508225
    ·
      exact oddBlockSound 11 3506177 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3508225 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3512321
    ·
      exact oddBlockSound 11 3510273 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3512321 checked4 i (by omega) (by omega)

end Juggler.Block428
