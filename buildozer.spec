[app]
title = Etiquetadora Musica
package.name = etiquetadoramusica
package.domain = org.ejemplo
source.dir = .
source.include_exts = py,png,jpg,kv,atlas
version = 0.1
requirements = python3,kivy
orientation = portrait
fullscreen = 0
android.permissions = READ_EXTERNAL_STORAGE,WRITE_EXTERNAL_STORAGE,READ_MEDIA_AUDIO

[buildozer]
log_level = 2
warn_on_root = 1

[android]
android.api = 34
android.build_tools_version = 34.0.0
android.ndk_api = 21
android.accept_sdk_license = True
android.sdk_path = /usr/local/lib/android/sdk
android.ndk_path = /usr/local/lib/android/sdk/ndk/27.3.13750724
