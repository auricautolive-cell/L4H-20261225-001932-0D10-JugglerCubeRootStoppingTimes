import Juggler.Descent

namespace Juggler.Block410

private theorem checked1 : oddBlock 11 3358721 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3360769 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3362817 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3364865 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3358721 ≤ i) (hi : i < 3366913) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3362817
  ·
    by_cases cut1_2 : i < 3360769
    ·
      exact oddBlockSound 11 3358721 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3360769 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3364865
    ·
      exact oddBlockSound 11 3362817 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3364865 checked4 i (by omega) (by omega)

end Juggler.Block410
