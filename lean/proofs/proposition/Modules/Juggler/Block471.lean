import Juggler.Descent

namespace Juggler.Block471

private theorem checked1 : oddBlock 11 3858433 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3860481 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3862529 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3864577 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3858433 ≤ i) (hi : i < 3866625) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3862529
  ·
    by_cases cut1_2 : i < 3860481
    ·
      exact oddBlockSound 11 3858433 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3860481 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3864577
    ·
      exact oddBlockSound 11 3862529 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3864577 checked4 i (by omega) (by omega)

end Juggler.Block471
