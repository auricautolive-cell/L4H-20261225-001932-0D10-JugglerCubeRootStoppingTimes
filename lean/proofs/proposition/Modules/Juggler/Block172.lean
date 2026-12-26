import Juggler.Descent

namespace Juggler.Block172

private theorem checked1 : oddBlock 11 1409025 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1411073 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1413121 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1415169 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1409025 ≤ i) (hi : i < 1417217) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1413121
  ·
    by_cases cut1_2 : i < 1411073
    ·
      exact oddBlockSound 11 1409025 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1411073 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1415169
    ·
      exact oddBlockSound 11 1413121 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1415169 checked4 i (by omega) (by omega)

end Juggler.Block172
