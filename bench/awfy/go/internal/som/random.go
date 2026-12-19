package som

// Random matches the official AWFY SOM linear congruential generator.
type Random struct {
	seed int32
}

// NewRandom constructs a Random generator initialized with seed 74755.
func NewRandom() Random {
	return Random{seed: 74755}
}

// Next advances the generator state and returns the next pseudo-random integer.
func (r *Random) Next() int32 {
	r.seed = ((r.seed * 1309) + 13849) & 65535
	return r.seed
}
