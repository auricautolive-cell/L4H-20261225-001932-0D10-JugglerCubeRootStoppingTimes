import Juggler.Descent

namespace Juggler.Block153

private theorem checked1 : oddBlock 11 1253377 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1255425 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1257473 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1259521 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1253377 ≤ i) (hi : i < 1261569) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1257473
  ·
    by_cases cut1_2 : i < 1255425
    ·
      exact oddBlockSound 11 1253377 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1255425 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1259521
    ·
      exact oddBlockSound 11 1257473 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1259521 checked4 i (by omega) (by omega)

end Juggler.Block153
