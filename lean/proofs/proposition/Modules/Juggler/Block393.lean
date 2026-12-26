import Juggler.Descent

namespace Juggler.Block393

private theorem checked1 : oddBlock 11 3219457 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3221505 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3223553 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3225601 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3219457 ≤ i) (hi : i < 3227649) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3223553
  ·
    by_cases cut1_2 : i < 3221505
    ·
      exact oddBlockSound 11 3219457 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3221505 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3225601
    ·
      exact oddBlockSound 11 3223553 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3225601 checked4 i (by omega) (by omega)

end Juggler.Block393
