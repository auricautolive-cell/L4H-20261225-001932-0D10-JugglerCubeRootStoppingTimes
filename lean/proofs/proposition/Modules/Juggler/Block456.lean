import Juggler.Descent

namespace Juggler.Block456

private theorem checked1 : oddBlock 11 3735553 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3737601 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3739649 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3741697 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3735553 ≤ i) (hi : i < 3743745) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3739649
  ·
    by_cases cut1_2 : i < 3737601
    ·
      exact oddBlockSound 11 3735553 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3737601 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3741697
    ·
      exact oddBlockSound 11 3739649 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3741697 checked4 i (by omega) (by omega)

end Juggler.Block456
