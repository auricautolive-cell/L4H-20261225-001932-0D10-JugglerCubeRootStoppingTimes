import Juggler.Descent

namespace Juggler.Block147

private theorem checked1 : oddBlock 11 1204225 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1206273 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1208321 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1210369 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1204225 ≤ i) (hi : i < 1212417) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1208321
  ·
    by_cases cut1_2 : i < 1206273
    ·
      exact oddBlockSound 11 1204225 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1206273 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1210369
    ·
      exact oddBlockSound 11 1208321 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1210369 checked4 i (by omega) (by omega)

end Juggler.Block147
