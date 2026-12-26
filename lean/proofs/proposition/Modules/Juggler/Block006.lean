import Juggler.Descent

namespace Juggler.Block006

private theorem checked1 : oddBlock 11 49153 = true := by decide +kernel
private theorem checked2 : oddBlock 11 51201 = true := by decide +kernel
private theorem checked3 : oddBlock 11 53249 = true := by decide +kernel
private theorem checked4 : oddBlock 11 55297 = true := by decide +kernel

theorem covered (i : Nat) (lo : 49153 ≤ i) (hi : i < 57345) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 53249
  ·
    by_cases cut1_2 : i < 51201
    ·
      exact oddBlockSound 11 49153 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 51201 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 55297
    ·
      exact oddBlockSound 11 53249 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 55297 checked4 i (by omega) (by omega)

end Juggler.Block006
