#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Light {
    Red,
    Yellow,
    Green,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Signal {
    Stop,
    Caution,
    Go,
}

pub fn next_light(light: Light) -> Light {
    match light {
        Light::Red => Light::Green,
        Light::Green => Light::Yellow,
        Light::Yellow => Light::Red,
    }
}

pub fn to_signal(light: Light) -> Signal {
    match light {
        Light::Red => Signal::Stop,
        Light::Yellow => Signal::Caution,
        Light::Green => Signal::Go,
    }
}

pub fn can_proceed(light: Light, emergency: bool) -> bool {
    if emergency {
        true
    } else {
        match light {
            Light::Green => true,
            Light::Red | Light::Yellow => false,
        }
    }
}
