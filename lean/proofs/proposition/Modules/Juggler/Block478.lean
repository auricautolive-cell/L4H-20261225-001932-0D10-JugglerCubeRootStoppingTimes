import Juggler.Descent

namespace Juggler.Block478

private theorem checked1 : oddBlock 11 3915777 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3917825 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3919873 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3921921 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3915777 ≤ i) (hi : i < 3923969) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3919873
  ·
    by_cases cut1_2 : i < 3917825
    ·
      exact oddBlockSound 11 3915777 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3917825 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3921921
    ·
      exact oddBlockSound 11 3919873 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3921921 checked4 i (by omega) (by omega)

end Juggler.Block478
