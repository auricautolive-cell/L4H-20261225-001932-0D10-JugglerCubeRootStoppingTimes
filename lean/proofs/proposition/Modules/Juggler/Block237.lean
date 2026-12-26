import Juggler.Descent

namespace Juggler.Block237

private theorem checked1 : oddBlock 11 1941505 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1943553 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1945601 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1947649 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1941505 ≤ i) (hi : i < 1949697) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1945601
  ·
    by_cases cut1_2 : i < 1943553
    ·
      exact oddBlockSound 11 1941505 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1943553 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1947649
    ·
      exact oddBlockSound 11 1945601 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1947649 checked4 i (by omega) (by omega)

end Juggler.Block237
