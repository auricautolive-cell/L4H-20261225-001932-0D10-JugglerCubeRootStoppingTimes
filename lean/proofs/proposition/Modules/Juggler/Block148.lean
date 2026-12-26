import Juggler.Descent

namespace Juggler.Block148

private theorem checked1 : oddBlock 11 1212417 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1214465 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1216513 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1218561 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1212417 ≤ i) (hi : i < 1220609) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1216513
  ·
    by_cases cut1_2 : i < 1214465
    ·
      exact oddBlockSound 11 1212417 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1214465 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1218561
    ·
      exact oddBlockSound 11 1216513 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1218561 checked4 i (by omega) (by omega)

end Juggler.Block148
